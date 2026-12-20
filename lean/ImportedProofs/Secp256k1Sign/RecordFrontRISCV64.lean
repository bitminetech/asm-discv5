import ImportedProofs.Secp256k1Sign.RecordContentTraceRISCV64
import ImportedProofs.Secp256k1Sign.RecordBeforeRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Secp256k1.Sign.RISCV64 (linkedText)
open Discv5.IDSign.RISCV64 (Nested SignText)
attribute [local irreducible] reference signature wire

variable {sk sk' : Vector UInt8 32} {scope scope' : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {other : MemorySchedule scope'.protected}
  {c : Nested (linkedAddress l + relative l .sign)}

structure Resources (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    {scope : BorrowScope} (schedule : MemorySchedule scope.protected) (authority : Authority) : Prop where
  data : StateInput initial.mem (statePtr initial) x sk
  before : BeforeAssets layout p l initial entered
  boundary : SignBoundary layout p l (statePtr initial) initial entered schedule
  images : DigestAssets layout p l (workPtr initial) x initial entered authority
  mounted : Mounted (statePtr initial) (workPtr initial) (linkedAddress l + relative l .sign) initial
  text : SignText (linkedAddress l + relative l .sign) initial
  off : ∀ q, linkedText (linkedAddress l + relative l .sign) q → ¬storage (workPtr initial) 2224 0 q
  rights : ScopedPermissions scope initial.mem

structure FrontEvents where
  sequenceBytes : List RLPUInt.RISCV64.Access
  fields : List RoundEvents
  header : List RLPHeader.RISCV64.Access
  body : List Copy.RISCV64.Access
  digest : List Access

def FrontEvents.start (e : FrontEvents) (l : LinkLayout) (tick : Nat) :=
  contentTick l tick e.sequenceBytes e.fields

def FrontEvents.signTick (e : FrontEvents) (l : LinkLayout) (tick : Nat) (r : CPU) :=
  dispatchTick l (e.start l tick) e.header e.body r + (slice l 51 3).length + 1

structure Front (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (i : CPU) (entered : RegisterMachine) (x : Input) (sk : Vector UInt8 32)
    {scope : BorrowScope} (schedule : MemorySchedule scope.protected)
    (plan : Policy layout p) (tick : Nat) (e : FrontEvents) (r out : CPU)
    (child : RegisterMachine) (c : Nested (linkedAddress l + relative l .sign)) : Prop where
  ran : ∃ m s a n u t v w z final,
    Prefix layout p l x sk i entered plan tick m s a e.sequenceBytes e.fields ∧
    Enclosed layout p l (statePtr i) (workPtr i) x sk i entered plan (e.start l tick)
      s a n u t e.header v w r e.body ∧
    Dispatch layout p l .digest plan (digestTick l (e.start l tick) e.header e.body) r (slice l 45 5)
      (resumeAt plan (appendTick l (e.start l tick) e.header) e.body w) z ∧
    Ready layout p l i entered (digestCall l r) z ∧
    HashRun layout p l (statePtr i) (workPtr i) x r z plan
      (hashTick l (e.start l tick) e.header e.body) final out e.digest ∧
    Dispatch layout p l .sign plan (dispatchTick l (e.start l tick) e.header e.body r)
      out (slice l 51 3) final child
  signer : AtSigner layout p l (statePtr i) i entered x sk i.mem out child c schedule

theorem Resources.front (h : Resources layout p l initial entered x sk schedule authority)
    (plan : Policy layout p) (tick : Nat) (fit : (payload x).length ≤ 233) :
    ∃ e r out child c, Front layout p l initial entered x sk schedule plan tick e r out child c := by
  obtain ⟨m,s,a,trace,fields,first⟩ := h.before.payload h.data plan tick
  obtain ⟨n,u,t,xs,v,w,r,ys,second⟩ := first.run.enclose (now := contentTick l tick trace fields)
    fit h.before.helpers
  obtain ⟨z,final,out,events,dispatch,ready,hashed,child,c,call,signer⟩ :=
    second.reach h.data first.run h.boundary h.images h.before.helpers.seen h.mounted h.text h.off h.rights
  exact ⟨⟨trace,fields,xs,ys,events⟩,r,out,child,c,
    ⟨m,s,a,n,u,t,v,w,z,final,first,second,dispatch,ready,hashed,call⟩,signer⟩

theorem Resources.decline (h : Resources layout p l initial entered x sk schedule authority)
    (plan : Policy layout p) (tick : Nat) (long : 233 < (payload x).length) :
    ∃ m v z trace fields out, Prefix layout p l x sk initial entered plan tick m v z trace fields ∧
      ReturnPath layout p l initial entered x sk plan (contentTick l tick trace fields) v z out := by
  obtain ⟨m,v,z,trace,fields,first⟩ := h.before.payload h.data plan tick
  obtain ⟨point,saved⟩ := first.run.reject long
  obtain ⟨out,exit⟩ := point.return_path saved first.run.outcome.2.2.1 h.boundary.os
    h.before.restore plan (contentTick l tick trace fields)
  exact ⟨m,v,z,trace,fields,out,first,exit⟩

theorem Front.public {i j right env k e e' r r' out out' child child' d}
    (one : Front layout p l i entered x sk schedule plan tick e r out child c)
    (two : Front layout p l j right x sk' other env k e' r' out' child' d)
    (ptr : statePtr i = statePtr j) (sp : i.reg 2 = j.reg 2) : e = e' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,first,contentRun,_,_,digestRun,_⟩ := one.ran
  obtain ⟨_,_,_,_,_,_,_,_,_,_,second,contentRun',_,_,digestRun',_⟩ := two.ran
  obtain ⟨seqEq,rounds⟩ := first.run.public second.run ptr sp
  have work : workPtr i = workPtr j := by rw [workPtr,workPtr,frameSP,frameSP,sp]
  rw [ptr,work] at contentRun digestRun
  obtain ⟨header,body,digest⟩ := contentRun.hash_public contentRun' digestRun digestRun'
  cases e;cases e'
  simp only at seqEq rounds header body digest
  rw [seqEq,rounds,header,body,digest]

end Discv5.RecordBuild.RISCV64
