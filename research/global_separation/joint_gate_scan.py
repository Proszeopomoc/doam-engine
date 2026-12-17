def gp(a,b,n,p):
 x,y=1,0
 while n:
  if n&1:x,y=(x*a-y*b)%p,(x*b+y*a)%p
  a,b=(a*a-b*b)%p,(2*a*b)%p
  n//=2
 return x,y
m,x=48,4
for k in range(1,241):
 m*=42
 a=gp(8,1,x,m)[0]
 b,c=gp(-4,7,x,m)
 y=(-68*a-8*b+2*c)%m
 if x!=y and y%65==19:print(k,y%107,y%1002857,flush=True)
 x=y
