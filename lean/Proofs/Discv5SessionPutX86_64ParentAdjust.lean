import Proofs.Discv5SessionPutX86_64SelectionWindow
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionFind.X86_64 (adjusts adjustment_bool)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem parent_adjustments_at_offsets : offsets.all (fun off =>
    match decode (Image.x86_64.drop off) with
    | none => false
    | some i => if adjusts i then off == offsets[6]! || off == offsets[51]! else true) = true := by decide +kernel

theorem copy_never_adjusts : Discv5.Copy.X86_64.instructions.all (fun i => !adjusts i) = true := by decide +kernel

theorem fetch_adjust_pc {base : Address} {s : Cpu} {i : Instr}
    (images : Images base s) (fetched : fetch base s = some i) (h : StackAdjustment i) :
    s.rip = sitePC base 6 ∨ s.rip = sitePC base 51 ∨
    s.rip = Discv5.SessionFind.X86_64.sitePC (findTarget base) 6 ∨
    s.rip = Discv5.SessionFind.X86_64.sitePC (findTarget base) 33 := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  next inside =>
    split at fetched
    next member =>
      rw [images.1] at fetched
      have certified := List.all_eq_true.mp parent_adjustments_at_offsets _ member
      rw [fetched] at certified
      simp only at certified
      rw [adjustment_bool h] at certified
      simp only [if_true, Bool.or_eq_true, beq_iff_eq] at certified
      have pc : s.rip = base + BitVec.ofNat 64 (s.rip - base).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rcases certified with k | k
      · left; simpa only [sitePC, k] using pc
      · right; left; simpa only [sitePC, k] using pc
    next => contradiction
  next outside =>
    split at fetched
    next copyInside =>
      have member := copy_fetch_member fetched
      have cert := List.all_eq_true.mp copy_never_adjusts _ member
      rw [adjustment_bool h] at cert
      contradiction
    next copyOutside =>
      have found := Discv5.SessionFind.X86_64.fetch_adjust_pc images.2.1 images.2.2.1 fetched h
      exact Or.inr (Or.inr found)
end Discv5.SessionPut.X86_64
