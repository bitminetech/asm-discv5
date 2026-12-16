import Proofs.Discv5CandidateInsertRISCV64Fetch
import Models.Discv5CandidateInsertRISCV64Replay
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement jump_link put_replace)
open Discv5.CandidateFind.RISCV64 (executeScalar)

set_option maxRecDepth 4096

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (left : Kept s t) (right : Kept t u) : Kept s u :=
  ⟨fun r stable => (right.registers r stable).trans (left.registers r stable),
    right.tags.trans left.tags, right.effects.trans left.effects,
    right.cycles.trans left.cycles, right.choices.trans left.choices⟩

theorem Frame.refl (p : Placement) (s : Machine) : Frame p s s :=
  ⟨⟨Kept.refl s, RAMFrame.refl _ _⟩, fun _ _ => rfl,rfl,rfl⟩

/-- This implementation and its callees leave a3 and a4 intact even though
    the public environment permits both registers to vary. -/
def localWrite (r : Register) : Bool :=
  writableRegister r && r != .x13 && r != .x14

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (allowed : localWrite r = true) :
    Frame p s (Discv5.RISCV64.LinuxRAM.put t r value) := by
  have perm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
  have n13 : Register.x13 ≠ r := by rintro rfl; contradiction
  have n14 : Register.x14 ≠ r := by rintro rfl; contradiction
  refine ⟨⟨frame.stable.1.trans ?_, frame.stable.2⟩, frame.outside,
    (read_put_other t r _ value n13).trans frame.a3,(read_put_other t r _ value n14).trans frame.a4⟩
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro g kept
  exact read_put_other t r g value (fun equal => by subst r; rw [perm] at kept; contradiction)

theorem Replay.append {base stop : Address} {s t u : Machine} {front back : List Access}
    (first : Replay base stop s front t) (rest : Replay base stop t back u) :
    Replay base stop s (front ++ back) u := by
  induction first with
  | done => exact rest
  | next i pc inside fetch decode run _ ih => exact .next i pc inside fetch decode run (ih rest)
  | child callee offset linked pc inside caller child returned _ ih =>
    rw [List.append_assoc]
    exact .child callee offset linked pc inside caller child returned (ih rest)

def fallPC (base : Address) (i : SiteIndex) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepared (base : Address) (i : SiteIndex) (s : Machine) : Machine := put s .nextPC (fallPC base i)

def observation (s : Machine) (base : Address) (i : SiteIndex) : Access :=
  observe s (sitePC base i) (siteAt i)

theorem site_contained {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : SiteIndex) : InputCode base (sitePC base i) := by
  refine ⟨code base, code_listed base, offset_in_region (entry.textValid _ (code_listed base)) ?_⟩
  have bounds := (site_fits i).2.1
  have fit : image.length < executableExtent := by decide +kernel
  change (siteAt i).offset < executableExtent
  omega

theorem retire_at {p : Placement} {s t updated : Machine} {base target : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i))
    (scalar : (executeScalar (siteAt i).scalar).run (prepared base i t) =
      .ok (.Retire_Success ()) updated)
    (next : updated.regs.get? .nextPC = some target) :
    Replay base (link s) t [observation t base i] (put updated .PC target) := by
  have away : sitePC base i ≠ link s := fun eq => entry.linkOutside (eq ▸ site_contained entry i)
  refine .next i pc away (fetched entry frame i pc) (actual_decoded entry frame i) ?_ (.done _)
  have getPC : (get_arch_pc ()).run t = .ok (sitePC base i) t := run_read t .PC _ pc
  unfold prepared fallPC at scalar
  simp only [retireDecoded, Discv5.CandidateFind.RISCV64.retireDecoded,
    run_bind, getPC, run_next_pc, scalar_of_site (listed i), scalar, run_tick _ _ next, run_pure]

def enterChild (base : Address) (offset : Nat) (callee : Callee) (s : Machine) : Machine :=
  put (put (put s .nextPC (childPC base callee)) .x1 (resumePC base offset)) .PC (childPC base callee)

theorem enter_child {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex) (callee : Callee)
    (pc : t.regs.get? .PC = some (sitePC base i)) (imm : BitVec 21)
    (opcode : (siteAt i).scalar = .JAL (imm, .Regidx 1))
    (size : (siteAt i).encoding.width = 4)
    (edge : BitVec.ofNat 64 (siteAt i).offset + imm.signExtend 64 = callee.targetDelta)
    (halfword : Sail.BitVec.access (childPC base callee) 0 = 0#1) :
    let u := enterChild base (siteAt i).offset callee t
    Replay base (link s) t [observation t base i] u ∧
      Frame p s u ∧ u.regs.get? .PC = some (childPC base callee) ∧
      u.regs.get? .x1 = some (resumePC base (siteAt i).offset) ∧ u.mem = t.mem := by
  let ready := prepared base i t
  let resume := resumePC base (siteAt i).offset
  let child := childPC base callee
  have preparedFrame := frame.put .nextPC (fallPC base i) rfl
  have preservedPC : ready.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have continuation : fallPC base i = resume := by
    unfold fallPC sitePC resume
    rw [size, address_offset]
    rfl
  have fall : ready.regs.get? .nextPC = some resume := (read_put _ _ _).trans (congrArg some continuation)
  have address : sitePC base i + imm.signExtend 64 = child := by
    unfold sitePC child childPC
    rw [BitVec.add_assoc, edge]
  have effect := jump_link imm (sitePC base i) resume preservedPC fall
    (address.symm ▸ halfword) (entry.platform.profile ready preparedFrame.stable.1).1
  rw [address] at effect
  let changed := put (put t .nextPC child) .x1 resume
  have executed : (executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) changed := by
    rw [opcode]
    change (Discv5.Bucket.RISCV64.executeScalar (.JAL (imm, .Regidx 1))).run ready = _
    rw [effect]
    unfold changed ready prepared
    rw [put_replace]
  have next : changed.regs.get? .nextPC = some child :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact ⟨retire_at entry frame i pc executed next,
    ((frame.put .nextPC child rfl).put .x1 resume rfl).put .PC child rfl,
    read_put _ _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), rfl⟩

end Discv5.CandidateInsert.RISCV64
