import Proofs.Discv5SessionPutX86_64ScanWindow
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.X86_64 (StackAdjustment)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def adjusts (i : Instr) : Bool :=
  match i.op with
  | .bin .sub .q (.reg .rsp) (.imm _) | .bin .add .q (.reg .rsp) (.imm _) => true
  | _ => false

theorem adjustment_bool {i : Instr} (h : StackAdjustment i) : adjusts i = true := by
  rcases h with ⟨v,n,rfl⟩ | ⟨v,n,rfl⟩ <;> rfl

theorem adjustments_at_offsets : offsets.all (fun off =>
    match decode (Image.x86_64.drop off) with
    | none => false
    | some i => if adjusts i then off == offsets[6]! || off == offsets[33]! else true) = true := by decide +kernel

theorem equal_never_adjusts : Discv5.Model.ByteEqual.X86_64.instructions.all (fun i => !adjusts i) = true := by decide +kernel

theorem fetch_adjust_pc {base : Address} {s : Cpu} {i : Instr}
    (own : ImageLoaded base s.mem) (callee : Discv5.Model.ByteEqual.X86_64.ImageLoaded (target base) s.mem)
    (fetched : fetch base s = some i) (h : StackAdjustment i) :
    s.rip = sitePC base 6 ∨ s.rip = sitePC base 33 := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  next inside =>
    split at fetched
    next member =>
      rw [own] at fetched
      have certified := List.all_eq_true.mp adjustments_at_offsets _ member
      rw [fetched] at certified
      simp only at certified
      rw [adjustment_bool h] at certified
      simp only [if_true, Bool.or_eq_true, beq_iff_eq] at certified
      have pc : s.rip = base + BitVec.ofNat 64 (s.rip - base).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rcases certified with k | k
      · left; simpa only [sitePC, k] using pc
      · right; simpa only [sitePC, k] using pc
    next => contradiction
  next outside =>
    unfold Discv5.Model.ByteEqual.X86_64.fetch at fetched
    cases atSite : Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - target base).toNat with
    | none => rw [atSite] at fetched; contradiction
    | some site =>
      have off := List.find?_some atSite
      simp only [beq_iff_eq] at off
      have atPC : s.rip = Discv5.Model.ByteEqual.X86_64.sitePC (target base) site := by
        unfold Discv5.Model.ByteEqual.X86_64.sitePC
        rw [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have actual := Discv5.Model.ByteEqual.X86_64.fetch_instruction callee site atPC
      have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! := Option.some.inj (fetched.symm.trans actual)
      subst i
      have member : Discv5.Model.ByteEqual.X86_64.instructions[site.val]! ∈ Discv5.Model.ByteEqual.X86_64.instructions := by
        rw [getElem!_pos Discv5.Model.ByteEqual.X86_64.instructions site.val site.isLt]
        exact List.getElem_mem site.isLt
      have cert := List.all_eq_true.mp equal_never_adjusts _ member
      rw [adjustment_bool h] at cert
      contradiction
end Discv5.SessionFind.X86_64
