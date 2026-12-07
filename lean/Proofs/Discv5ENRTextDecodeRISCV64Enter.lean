import Proofs.Discv5ENRTextDecodeRISCV64TraceSteps
import Proofs.Discv5ENRTextDecodeRISCV64Data

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView)

def linear (s : Machine) (r : GPR) (v target : Address) : Machine :=
  put (r.set (put s .nextPC target) v) .PC target

theorem linear_get_same (s : Machine) (r : GPR) (v target : Address) (writable : r ≠ .x0) :
    r.get (linear s r v target) = some v := by
  rw [linear,GPR.get_pc,GPR.set_same _ _ _ writable]

theorem linear_get_other (s : Machine) (r q : GPR) (v target : Address) (apart : q ≠ r) :
    q.get (linear s r v target) = q.get s := by
  rw [linear,GPR.get_pc,GPR.set_ne _ _ _ _ apart,GPR.get_next]

theorem linear_memory (s : Machine) (r : GPR) (v target : Address) :
    (linear s r v target).mem = s.mem := by
  unfold linear
  change (r.set (put s .nextPC target) v).mem = s.mem
  rw [GPR.set_memory]
  rfl

def afterOutputPtr (s : Machine) (b out : Address) : Machine := linear s .x18 out (b+30#64)
def afterInputPtr (s : Machine) (b inAddr out : Address) : Machine :=
  linear (afterOutputPtr s b out) .x5 inAddr (b+32#64)
def afterInvalid (s : Machine) (b inAddr out : Address) : Machine :=
  linear (afterInputPtr s b inAddr out) .x10 5 (b+34#64)
def countWord (p : Placement) (s : Machine) (inAddr : Address) : Address :=
  mappedBytes (codeView p s) (inAddr+16#64) 8
def afterTextCount (p : Placement) (s : Machine) (b inAddr out : Address) : Machine :=
  linear (afterInvalid s b inAddr out) .x19 (countWord p s inAddr) (b+38#64)
def afterMinimum (p : Placement) (s : Machine) (b inAddr out : Address) : Machine :=
  linear (afterTextCount p s b inAddr out) .x17 4 (b+40#64)
def afterCountBranch (p : Placement) (s : Machine) (b inAddr out : Address) : Machine :=
  let staged := put (afterMinimum p s b inAddr out) .nextPC (b+44#64)
  if (countWord p s inAddr).toNat < 4 then put (put staged .nextPC (b+326#64)) .PC (b+326#64)
  else put staged .PC (b+44#64)

structure IngressGrant (p : Placement) (s : Machine) (base inputAddr outputAddr : Address) : Prop where
  start : ExecutionBoundary p s base
  atPC : s.regs.get? .PC = some (base+28#64)
  source : GPR.x10.get s = some inputAddr
  dest : GPR.x11.get s = some outputAddr
  outputPtr : ExecutionBoundary p (afterOutputPtr s base outputAddr) base
  inputPtr : ExecutionBoundary p (afterInputPtr s base inputAddr outputAddr) base
  invalid : ExecutionBoundary p (afterInvalid s base inputAddr outputAddr) base
  count : ExecutionBoundary p (afterTextCount p s base inputAddr outputAddr) base
  minimum : ExecutionBoundary p (afterMinimum p s base inputAddr outputAddr) base
  countGrant : ReadBoundary p (put (afterInvalid s base inputAddr outputAddr) .nextPC (base+38#64))
    (inputAddr+16#64) 8
  countAligned : (inputAddr+16#64).toNat % 8 = 0
  branchCompressed : let staged := put (afterMinimum p s base inputAddr outputAddr) .nextPC (base+44#64)
    (currentlyEnabled .Ext_Zca).run staged = .ok true staged

private theorem even_base_offset {b : Address} (aligned : b.toNat % 4 = 0) (off : Nat) (even : off % 2 = 0) :
    Sail.BitVec.access (b + BitVec.ofNat 64 off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

def ingressTrace (base input : Address) : List PublicAccess :=
  pcEvents base [28,30,32] ++ [dataReadEvent base 34 (input+16#64) 8] ++ pcEvents base [38,40]

set_option maxHeartbeats 1800000 in
theorem enter_observed {p : Placement} {s : Machine} {base inputAddr outputAddr : Address}
    (entry : IngressGrant p s base inputAddr outputAddr) :
    ObservedSteps base s (ingressTrace base inputAddr) (afterCountBranch p s base inputAddr outputAddr) := by
  let a := afterOutputPtr s base outputAddr
  have c14 : Cursor p base 14 s := ⟨entry.start,entry.atPC⟩
  have one := move_at 14 .x11 .x18 outputAddr c14 rfl entry.dest
  have fst : (retireWithin base).run s = .ok true a := by
    have pc : sitePC base 14 + BitVec.ofNat 64 (siteAt 14).encoding.width = base+30#64 := by
      change base+28#64+2#64 = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at one
    rw [pc] at one
    exact one
  let b := afterInputPtr s base inputAddr outputAddr
  have c15 : Cursor p base 15 a := ⟨entry.outputPtr,read_put _ _ _⟩
  have two := move_at 15 .x10 .x5 inputAddr c15 rfl
    ((linear_get_other _ _ _ _ _ (by decide)).trans entry.source)
  have snd : (retireWithin base).run a = .ok true b := by
    have pc : sitePC base 15 + BitVec.ofNat 64 (siteAt 15).encoding.width = base+32#64 := by
      change base+30#64+2#64 = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at two
    rw [pc] at two
    exact two
  let c := afterInvalid s base inputAddr outputAddr
  have c16 : Cursor p base 16 b := ⟨entry.inputPtr,read_put _ _ _⟩
  have three := addi_at 16 .x0 .x10 5 0 c16 rfl rfl
  have third : (retireWithin base).run b = .ok true c := by
    have pc : sitePC base 16 + BitVec.ofNat 64 (siteAt 16).encoding.width = base+34#64 := by
      change base+32#64+2#64 = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at three
    rw [pc] at three
    exact three
  let d := afterTextCount p s base inputAddr outputAddr
  have c17 : Cursor p base 17 c := ⟨entry.invalid,read_put _ _ _⟩
  let staged := put c .nextPC (base+38#64)
  have pointer : GPR.x5.get staged = some inputAddr := by
    rw [GPR.get_next,show c = linear b .x10 5 (base+34#64) from rfl,linear_get_other _ _ _ _ _ (by decide)]
    exact linear_get_same _ _ _ _ (by decide)
  have countMem : staged.mem = s.mem := by
    change c.mem = _
    unfold c afterInvalid afterInputPtr afterOutputPtr
    simp only [linear_memory]
  have countEq : mappedBytes (codeView p staged) (inputAddr+16#64) 8 = countWord p s inputAddr := by
    unfold countWord codeView Discv5.Copy.RISCV64.virtualMemory
    rw [countMem]
  have got := loadWord_from_grant entry.countGrant .x5 16 pointer rfl entry.countAligned
  have load : (vmem_read GPR.x5.index 16 8 (.Load .Data) false false false).run staged =
      .ok (.Ok (countWord p s inputAddr)) staged := by
    rwa [← countEq]
  have pc17 : sitePC base 17 + BitVec.ofNat 64 (siteAt 17).encoding.width = base+38#64 := by
    change base+34#64+4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have exactLoad : let pre := put c .nextPC (sitePC base 17 + BitVec.ofNat 64 (siteAt 17).encoding.width)
      (vmem_read GPR.x5.index ((16#12).signExtend 64) 8 (.Load .Data) false false false).run pre =
      .ok (.Ok (countWord p s inputAddr)) pre := by
    rw [pc17]
    exact load
  have four := word_load_at 17 .x5 .x19 16 (countWord p s inputAddr) c17 rfl exactLoad
  dsimp only at four
  rw [pc17] at four
  have c18 : Cursor p base 18 d := ⟨entry.count,read_put _ _ _⟩
  have five := addi_at 18 .x0 .x17 4 0 c18 rfl rfl
  let e := afterMinimum p s base inputAddr outputAddr
  have fifth : (retireWithin base).run d = .ok true e := by
    have pc : sitePC base 18 + BitVec.ofNat 64 (siteAt 18).encoding.width = base+40#64 := by
      change base+38#64+2#64 = _
      rw [BitVec.add_assoc]
      rfl
    dsimp only at five
    rw [pc] at five
    exact five
  have c19 : Cursor p base 19 e := ⟨entry.minimum,read_put _ _ _⟩
  have idxRead : GPR.x19.get e = some (countWord p s inputAddr) := by
    rw [show e = linear d .x17 4 (base+40#64) from rfl,linear_get_other _ _ _ _ _ (by decide)]
    exact linear_get_same _ _ _ _ (by decide)
  have limitRead : GPR.x17.get e = some 4 := linear_get_same _ _ _ _ (by decide)
  have target : sitePC base 19 + (286 : BitVec 13).signExtend 64 = base+326#64 := by
    change base+40#64+286#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 19 + BitVec.ofNat 64 (siteAt 19).encoding.width = base+44#64 := by
    change base+40#64+4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 19 + (286 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact even_base_offset entry.start.fetch.codeAligned 326 (by decide)
  have compressed : let pre := put e .nextPC (sitePC base 19 + BitVec.ofNat 64 (siteAt 19).encoding.width)
      (currentlyEnabled .Ext_Zca).run pre = .ok true pre := by
    rw [fall]
    exact entry.branchCompressed
  have six := branch_lower_at 19 .x19 .x17 286 (countWord p s inputAddr) 4 c19 rfl idxRead limitRead aligned compressed
  dsimp only at six
  rw [fall,target] at six
  have sixth : (retireWithin base).run e = .ok true (afterCountBranch p s base inputAddr outputAddr) := by
    unfold afterCountBranch
    by_cases small : (countWord p s inputAddr).toNat < 4
    · simpa only [show (4 : Address).toNat = 4 from rfl,small,if_true] using six
    · simpa only [show (4 : Address).toNat = 4 from rfl,small,if_false] using six
  have w1 := one_plain 14 c14.ordinary c14.pc fst rfl
  have w2 := one_plain 15 c15.ordinary c15.pc snd rfl
  have w3 := one_plain 16 c16.ordinary c16.pc third rfl
  have w4 := one_observed 17 c17.ordinary c17.pc four
  have field : GPR.x5.get c = some inputAddr := (GPR.get_next c .x5 (base+38#64)).symm.trans pointer
  have access := scalar_read_event (base:=base) (i:=17) (src:=.x5) (dst:=GPR.x19.index)
    (imm:=16#12) (width:=8) (unsigned:=false) rfl field
  rw [access] at w4
  have w5 := one_plain 18 c18.ordinary c18.pc fifth rfl
  have w6 := one_plain 19 c19.ordinary c19.pc sixth rfl
  exact w1.append (w2.append (w3.append (w4.append (w5.append w6))))

theorem enter {p : Placement} {s : Machine} {base inputAddr outputAddr : Address}
    (entry : IngressGrant p s base inputAddr outputAddr) :
    RunsFor base 6 s (afterCountBranch p s base inputAddr outputAddr) :=
  (enter_observed entry).monitored

end Discv5.ENRTextDecode.RISCV64
