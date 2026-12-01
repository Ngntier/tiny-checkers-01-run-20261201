import json,os,sys,urllib.request as R
U=os.environ.get("MAKEFUN_ENV_URL") or sys.exit("no env")
RF=[(q//4,(q%4)*2+q//4%2) for q in range(32)]
ST=[];MP=[];KP=[];ADV=(0,1,3,6,10,15,22,0);D=((0,1),(2,3))
for q in range(32):
 r,f=RF[q];s=[]
 for dr,df in((1,-1),(1,1),(-1,-1),(-1,1)):
  a=r+dr;b=f+df;s.append(a*4+b//2 if 0<=a<8 and 0<=b<8 else -1)
 ST.append(s)
 MP.append(ADV[r]+(2 if 2<=r<=5 and 2<=f<=5 else 0)+(0 if r else (4,0,7,0,3,0,7,0)[f]))
 KP.append(3*(min(f,7-f)+min(r,7-r))-6)
KV=200;MATE=100000;N=[0];LIM=12000
T={};H={};K=[0]*128
class A(Exception):pass
def ev(b,w,k,side):
 s=0;m=0
 for x,sg in((b,1),(w,-1)):
  while x:
   l=x&-x;q=l.bit_length()-1;x^=l;qq=q if sg>0 else 31-q
   if k>>q&1:m+=sg*KV;s+=sg*KP[qq]
   else:m+=sg*100;s+=sg*MP[qq]
 v=s+m*(24-(b|w).bit_count())//96
 return v if side==0 else -v
def jmp(s,q,kg,side,oc,th,cap,mv):
 a=0
 for d in((0,1,2,3) if kg else D[side]):
  z=ST[q][d]
  if z<0:continue
  t=ST[z][d]
  if t<0 or oc>>t&1:continue
  if th>>z&1:
   a=1;n=1<<z
   if not kg and((side==0 and t>=28)or(side==1 and t<4)):mv.append((s,t,cap|n))
   else:jmp(s,t,kg,side,oc^n,th^n,cap|n,mv)
 if not a and cap:mv.append((s,q,cap))
def gen(b,w,k,side):
 us=b if side==0 else w;th=w if side==0 else b;oc=b|w;mv=[]
 x=us
 while x:
  l=x&-x;q=l.bit_length()-1;x^=l;jmp(q,q,1 if k>>q&1 else 0,side,oc^l,th,0,mv)
 if mv:return mv,1
 x=us
 while x:
  l=x&-x;q=l.bit_length()-1;x^=l
  for d in((0,1,2,3) if k>>q&1 else D[side]):
   t=ST[q][d]
   if t>=0 and not oc>>t&1:mv.append((q,t,0))
 return mv,0
def mk(b,w,k,side,q,ply,m):
 f,t,cap=m;bf=1<<f;bt=1<<t;wk=k&bf
 if side==0:w&=~cap;b=b&~bf|bt
 else:b&=~cap;w=w&~bf|bt
 k&=~cap
 if wk:k=k&~bf|bt
 elif(side==0 and t>=28)or(side==1 and t<4):k|=bt
 return b,w,k,side^1,0 if cap else q+1,ply+1
def sr(b,w,k,side,q,ply,dep,al,be):
 N[0]+=1
 if N[0]>LIM:raise A
 if q>=40 or ply>=400:return 0
 mv,cp=gen(b,w,k,side)
 if not mv:return -MATE+ply
 a0=al
 if dep<=0:
  v=ev(b,w,k,side)
  if not cp:return v
  if v>=be:return v
  if v>al:al=v
 key=(b,w,k,side,q,ply);e=T.get(key)
 if e and e[0]>=dep and(e[2]==1 or(e[2]==2 and e[1]>=be)or(e[2]==3 and e[1]<=al)):return e[1]
 tm=e[3] if e else None
 mv.sort(key=lambda m:H.get((side,m[0],m[1]),0)+(1<<28 if tm is not None and m==tm else 0)+(m[2].bit_count()*1000+(m[2]&k).bit_count()*2000 if m[2] else 0)+(500 if not k>>m[0]&1 and((side==0 and m[1]>=28)or(side==1 and m[1]<4)) else 0)+(3000 if K[ply&127]==m else 0),reverse=True)
 best=v if dep<=0 else -MATE-1;bm=mv[0]
 for m in mv:
  nb,nw,nk,ns,nq,np=mk(b,w,k,side,q,ply,m)
  s=-sr(nb,nw,nk,ns,nq,np,dep-1,-be,-al)
  if s>best:best=s;bm=m
  if s>al:al=s
  if al>=be:
   if not m[2]:K[ply&127]=m;H[(side,m[0],m[1])]=H.get((side,m[0],m[1]),0)+dep*dep
   break
 T[key]=(dep,best,3 if best<=a0 else 2 if best>=be else 1,bm)
 return best
def parse(p):
 a=p.split();b=w=k=0
 for i,c in enumerate(a[0]):
  v='.bBwW'.find(c)
  if v:
   if v<3:b|=1<<i
   else:w|=1<<i
   if v%2==0:k|=1<<i
 return b,w,k,0 if a[1]=='b' else 1,int(a[2])
def choose(pos,legal,ply):
 if len(legal)==1:return legal[0]
 b,w,k,side,q=parse(pos);rm=[]
 for s in legal:
  pa=[(int(s[i+1])-1)*4+(ord(s[i])-97)//2 for i in range(0,len(s),2)];cap=0
  for x,y in zip(pa,pa[1:]):
   if abs(RF[x][0]-RF[y][0])==2:cap|=1<<(((RF[x][0]+RF[y][0])//2)*4+((RF[x][1]+RF[y][1])//2)//2)
  rm.append(((pa[0],pa[-1],cap),s))
 best=rm[0][1];sc={m:0 for m,_ in rm};N[0]=0
 for dep in range(1,17):
  try:
   al=-MATE-1;bb=best;rm.sort(key=lambda r:-sc[r[0]])
   for m,s in rm:
    nb,nw,nk,ns,nq,np=mk(b,w,k,side,q,ply,m)
    v=-sr(nb,nw,nk,ns,nq,np,dep-1,-MATE-1,-al)
    sc[m]=v
    if v>al:al=v;bb=s
   best=bb
   if al>=MATE-100:break
  except A:break
 return best
def post(p,o):
 r=R.Request(U+p,data=json.dumps(o).encode())
 try:
  with R.urlopen(r) as x:return json.load(x)
 except Exception as e:sys.exit(f"{p}: {e}")
while True:
 g=post("/game",{})
 if g["status"]=="done":break
 T.clear()
 while g["status"]=="your_move":
  g=post("/move",{"game":g["game"],"move":choose(g["position"],g["legal_moves"],g["plies"])})
