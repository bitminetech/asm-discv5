import ImportedProofs.Secp256k1Sign.RecordKeccakRISCV64

namespace Discv5.RecordBuild.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView hashReturnView hashReturnView_abi
  hashReturnView_lift hashReturnView_octet hashCallMemory_octet)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (LinkedImage HashNativeRun NativeEntry HashReturn hashReference)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.IDSign.RISCV64 (hashImage)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {layout : TranslatedMemory} {p : Placement} {linked : LinkedImage}
    {s t u : CPU} {m v n : RegisterMachine} {x : Input} {l : LinkLayout}
    {state work : Addr} {env plan : Policy layout p} {tick now : Nat}
    {events : List Copy.RISCV64.Access}

abbrev HashEntry (layout : TranslatedMemory) (p : Placement) (linked : LinkedImage)
    (s : CPU) (m : RegisterMachine) :=
  NativeEntry (hashLayout layout s) p.ordinary p linked (hashCallView layout s s) m

def ScopedRun (layout : TranslatedMemory) (p : Placement) (linked : LinkedImage)
    (s : CPU) (env : Policy layout p) (tick : Nat) (m : RegisterMachine)
    (events : List Access) (v : RegisterMachine) :=
  HashNativeRun (hashLayout layout s) p.ordinary linked (hashCallView layout s s)
    (scopedKeccak linked s env tick) m events v

theorem hashView_reads (s t : CPU) (q : Addr) (n : Nat) (read : s.mem.canRead q n = true) :
    (hashView s t).mem.canRead q n = true := by
  classical
  have byte (p : Addr) (ok : s.mem.canRead p 1 = true) : (hashView s t).mem.canRead p 1 = true := by
    by_cases off : outsideHash s p
    · rw [Crypto.ARM64.Imported.canRead_cells_eq _ s.mem p 1 (by
        intro j hj
        have z : j = 0 := by omega
        simp [z,hashView,off])]
      exact ok
    · rw [Crypto.ARM64.Imported.canRead_cells_eq _ (s.mem.write8 p (t.mem.read8 p)) p 1 (by
        intro j hj
        have z : j = 0 := by omega
        simp [z,hashView,off])]
      exact Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ ok
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have split (mem : Arm64.Memory) : mem.canRead q (n+1) = true ↔
        mem.canRead q 1 = true ∧ mem.canRead (q+1) n = true := by
      simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree]
      tauto
    obtain ⟨head,tail⟩ := (split _).mp read
    exact (split _).mpr ⟨byte _ head,ih _ tail⟩

theorem scoped_run (grant : HashEntry layout p linked s m)
    (env : Policy layout p) (tick : Nat) (selected : s.reg 13 = 1) :
    ∃ v t events, ScopedRun layout p linked s env tick m events v ∧
      VirtualState layout v t ∧ SystemRegistersAgree m v ∧ RAMFrame p.ordinary m v ∧
      HashReturn s t (hashReference s) ∧ InPlace s t ∧ Discv5.Reseed.RISCV64.SamePermission s t ∧
      (∀ q n, s.mem.canRead q n = true → t.mem.canRead q n = true) ∧
      ∀ q, outsideHash s q → t.mem.cells q = s.mem.cells q := by
  obtain ⟨v,t,events,ran,view,sys,ram,result,regs,frame⟩ :=
    keccak_run grant (scopedKeccak linked s env tick) selected
  have same (q : Addr) (off : outsideHash s q) : (hashReturnView s t).mem.read8 q = s.mem.read8 q :=
    (hashReturnView_octet s t q).trans ((Crypto.ARM64.Imported.read8_of_cell q (frame q off)).trans
      (hashCallMemory_octet layout s s.mem q))
  obtain ⟨mapped,returned⟩ := hashView_result (hashReturnView_lift view) (hashReturnView_abi result) same
  refine ⟨v,_,events,ran,mapped,sys,ram,returned,⟨regs.gp,regs.tp,regs.s8,regs.s9⟩,hashView_permissions _ _,hashView_reads _ _,?_⟩
  intro q off
  simp [hashView,off]

structure HashRun (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (state work : Addr)
    (x : Input) (s : CPU) (m : RegisterMachine) (env : Policy layout p) (tick : Nat)
    (v : RegisterMachine) (t : CPU) (seen : List Access) : Prop where
  entry : HashEntry layout p (hashImage l) (digestCall l s) m
  run : ScopedRun layout p (hashImage l) (digestCall l s) env tick m seen v
  view : VirtualState layout v t
  sys : SystemRegistersAgree m v
  frame : RAMFrame p.ordinary m v
  effects : NativeEffects m v
  source : (digestCall l s).reg 10 = work + 1408
  size : ((digestCall l s).reg 11).toNat = (content x).length
  dst : (digestCall l s).reg 12 = work + 1776
  selected : (digestCall l s).reg 13 = 1
  top : (digestCall l s).reg 2 + 112 = work
  link : (digestCall l s).reg 1 = linkedAddress l + 0x9c
  regs : InPlace (digestCall l s) t
  perms : Discv5.Reseed.RISCV64.SamePermission (digestCall l s) t
  outside : ∀ q, outsideHash (digestCall l s) q → t.mem.cells q = (digestCall l s).mem.cells q
  written : Hashed state work x s.mem t.mem
  pc : t.pc = linkedAddress l + 0x9c
  stack : t.reg 2 + 112 = work
  stateReg : t.reg 9 = state
  count : t.reg 18 = BitVec.ofNat 64 (payload x).length
  rc : t.reg 10 = 0
  readable : ∀ q n, (digestCall l s).mem.canRead q n = true → t.mem.canRead q n = true

theorem hash_run (body : AppendRun layout p l state work .content x [] u n plan now v s events)
    (code : CallerCode l s) (fit : (payload x).length ≤ 233) (st : u.reg 9 = state)
    (len : u.reg 18 = BitVec.ofNat 64 (payload x).length)
    (room : HashSpace state work (scratch (digestCall l s)))
    (grant : HashEntry layout p (hashImage l) (digestCall l s) m)
    (env : Policy layout p) (tick : Nat) :
    ∃ w t seen, HashRun layout p l state work x s m env tick w t seen := by
  obtain ⟨_,_,_,back,sp,stateReg,count,src,size,dst,select,mem,buffer⟩ := body.digest code fit
  obtain ⟨w,t,seen,run,view,sys,ram,returned,regs,perms,readable,frame⟩ := scoped_run grant env tick select
  obtain ⟨rc,value⟩ := digest_run returned select size fit buffer
  have top : (digestCall l s).reg 2 + 112 = work := by rw [sp];exact body.top
  refine ⟨w,t,seen,grant,run,view,sys,ram,HashNativeRun.nativeEffects run,src,size,dst,select,top,
    back,regs,perms,frame,?_,returned.returns.trans back,by rw [returned.sp];exact top,
    (returned.saved (9,16) (by decide +kernel) (by decide)).trans (stateReg.trans st),
    (returned.saved (18,24) (by decide +kernel) (by decide)).trans (count.trans len),rc,readable⟩
  apply room.hashed fit body.result.prior
  · intro q outside away
    have h := frame q ⟨outside,by rw [dst];exact away⟩
    rw [mem] at h
    exact h
  rw [dst] at value
  exact value

theorem HashRun.public {other : TranslatedMemory} {p' : Placement} {policy : Policy other p'}
    {s' t' : CPU} {m' v' : RegisterMachine} {xs ys : List Access}
    (one : HashRun layout p l state work x s m env tick v t xs)
    (two : HashRun other p' l state work x s' m' policy now v' t' ys) : xs = ys := by
  refine keccak_public_runs (s := hashCallView layout (digestCall l s) (digestCall l s))
    (t := hashCallView other (digestCall l s') (digestCall l s')) ?_ one.selected one.run two.run
  have same : (digestCall l s).reg 2 = (digestCall l s').reg 2 := by
    have eq := one.top.trans two.top.symm
    bv_omega
  refine ⟨one.source.trans two.source.symm,BitVec.eq_of_toNat_eq (one.size.trans two.size.symm),
    one.dst.trans two.dst.symm,?_,same,one.link.trans two.link.symm⟩
  change (digestCall l s).reg 13 = 0 ↔ (digestCall l s').reg 13 = 0
  rw [one.selected,two.selected]

end Discv5.RecordBuild.RISCV64
