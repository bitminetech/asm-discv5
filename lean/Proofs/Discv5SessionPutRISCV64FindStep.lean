import Proofs.Discv5SessionPutRISCV64ChildRetire
import Proofs.Discv5SessionPutRISCV64PatchSegment

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM)

private theorem find_observe_prepared (s : Machine) (pc next : Address) (site : Site) :
    Discv5.SessionFind.RISCV64.observed (put s .nextPC next) pc site =
      Discv5.SessionFind.RISCV64.observed s pc site := by
  apply congrArg (Discv5.SessionFind.RISCV64.observe pc site)
  unfold Discv5.SessionFind.RISCV64.effectiveAddress
  have x2 := read_put_other s .nextPC .x2 next (by decide)
  have x19 := read_put_other s .nextPC .x19 next (by decide)
  have x26 := read_put_other s .nextPC .x26 next (by decide)
  split <;> first | rfl | simp only [Discv5.SessionFind.RISCV64.stackPointer, x2, x19, x26]

private theorem compare_observe_prepared (s : Machine) (base next : Address) (site : Discv5.LoadBE.RISCV64.Site) :
    Discv5.Model.ByteEqual.RISCV64.observe base site (put s .nextPC next) =
      Discv5.Model.ByteEqual.RISCV64.observe base site s := by
  apply congrArg (Discv5.Model.ByteEqual.RISCV64.observationAt base site)
  have x10 := read_put_other s .nextPC .x10 next (by decide)
  have x11 := read_put_other s .nextPC .x11 next (by decide)
  split <;> first | rfl | simp only [Discv5.Model.ByteEqual.RISCV64.left,
    Discv5.Model.ByteEqual.RISCV64.right, x10, x11]

private theorem find_packet {p : Placement} {initial : Machine} {base : Address} {site : Site}
    (entry : Entry p initial base) (member : site ∈ Discv5.SessionFind.RISCV64.sites) :
    Span (findCode base) (findTarget base + BitVec.ofNat 64 site.offset) 4 ∧
      Sail.BitVec.access (findTarget base + BitVec.ofNat 64 site.offset) 0 = 0#1 := by
  have fit := List.all_eq_true.mp (by decide +kernel :
    Discv5.SessionFind.RISCV64.sites.all (fun s => decide (s.offset + 4 ≤ 140)) = true) _ member
  have bound := of_decide_eq_true fit
  have valid := (find_geometry entry).1
  refine ⟨Discv5.SessionFind.RISCV64.body_span valid bound, ?_⟩
  change (findTarget base).toNat + 140 ≤ 2^64 at valid
  have pos : (BitVec.ofNat 64 site.offset).toNat = site.offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have absolute : (findTarget base + BitVec.ofNat 64 site.offset).toNat =
      (findTarget base).toNat + site.offset := by
    rw [BitVec.toNat_add_of_lt (by rw [pos]; omega), pos]
  have aligned := find_target_aligned entry
  have offset := (Discv5.SessionFind.RISCV64.geometry member).1
  exact halfword_aligned_of_toNat _ (by rw [absolute]; omega)

theorem find_step_pair {p : Placement} {initial s t : Machine} {base : Address} (site : Site)
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (member : site ∈ Discv5.SessionFind.RISCV64.sites)
    (pc : s.regs.get? .PC = some (findTarget base + BitVec.ofNat 64 site.offset))
    (inside : findTarget base + BitVec.ofNat 64 site.offset ≠ findResume base)
    (fetched : (fetch ()).run s = .ok site.encoding.fetchResult s)
    (decoded : site.encoding.decode.run s = .ok site.instr s)
    (retired : (Discv5.SessionFind.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (granted : Granted p initial base (Discv5.SessionFind.RISCV64.observed s (findTarget base + BitVec.ofNat 64 site.offset) site))
    (alignment : AlignedWords [Discv5.SessionFind.RISCV64.observed s (findTarget base + BitVec.ofNat 64 site.offset) site]) :
    PatchSegment p initial base s [Discv5.SessionFind.RISCV64.observed s (findTarget base + BitVec.ofNat 64 site.offset) site] t ∧
      ObserveFrame p initial t := by
  let ip := findTarget base + BitVec.ofNat 64 site.offset
  let sequential := ip + BitVec.ofNat 64 site.encoding.width
  let prepared := put s .nextPC sequential
  let sem := Discv5.SessionFind.RISCV64.executeScalar site.scalar
  let access := Discv5.SessionFind.RISCV64.observed s ip site
  obtain ⟨packet, even⟩ := find_packet entry member
  have offStop : s.regs.get? .PC ≠ some (link initial) := by
    rw [pc]
    intro same
    have origin : (findCode base).Contains ip := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using packet 0 (by decide)
    exact entry.linkApart.1 (.inr (.inl (Option.some.inj same ▸ origin)))
  have original : Replay base (link initial) s [access] t :=
    .next offStop (.find (.caller site member pc inside fetched decoded retired (.done _))) (.done _)
  have scalar : Discv5.SessionFind.RISCV64.retireDecoded site.encoding.width site.instr = retireAction site.encoding.width sem := by
    unfold Discv5.SessionFind.RISCV64.retireDecoded retireAction sem
    rw [Discv5.SessionFind.RISCV64.scalar_of_site member]
    rfl
  obtain ⟨updated, next, effect, nextPc, rfl⟩ := invert_retire site.encoding.width sem pc (scalar ▸ retired)
  have preparedFrame := frame.put .nextPC sequential rfl
  have same : Discv5.SessionFind.RISCV64.observed prepared ip site = access := find_observe_prepared s ip sequential site
  obtain ⟨newFrame, transport⟩ := find_scalar site entry preparedFrame (same.symm ▸ granted)
    ((congrArg (fun e => AlignedWords [e]) same).symm ▸ alignment) (find_site_allowed member) effect
  refine ⟨.one original ?_, newFrame.put .PC next rfl⟩
  intro phys value peer
  let m := patchRAM s phys value
  have stable := patch_stable frame.1 peer value
  obtain ⟨compressed, pads⟩ := entry.platform.profile m stable.1
  have fetched' := fetch_transport entry frame peer value pc even packet (fun _ h => .inr (.inl h))
    (fun stable a width size span => entry.platform.fetchRAM _ stable a width size (.inr (.inl span))) fetched
  have decoded' := Discv5.SessionFind.RISCV64.decoded m compressed pads member
  have retired' := make_retire site.encoding.width sem (s := m) pc (transport phys value peer) nextPc
  have sameAccess : Discv5.SessionFind.RISCV64.observed m ip site = access := rfl
  exact sameAccess ▸ .next offStop (.find (.caller site member pc inside fetched' decoded'
    (scalar.symm ▸ retired') (.done _))) (.done _)

open Discv5.Model.ByteEqual.RISCV64 in
theorem compare_step_pair {p : Placement} {initial s t : Machine} {base : Address}
    (site : Discv5.LoadBE.RISCV64.Site)
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
    (pc : s.regs.get? .PC = some (Discv5.SessionFind.RISCV64.target (findTarget base) + BitVec.ofNat 64 site.offset))
    (inside : Discv5.SessionFind.RISCV64.target (findTarget base) + BitVec.ofNat 64 site.offset ≠ findResume base)
    (fetched : (fetch ()).run s = .ok (fetchResult site.encoding) s)
    (decoded : site.encoding.decode.run s = .ok site.instr s)
    (retired : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (granted : Granted p initial base (Discv5.SessionFind.RISCV64.childAccess
      (Discv5.Model.ByteEqual.RISCV64.observe (Discv5.SessionFind.RISCV64.target (findTarget base)) site s))) :
    PatchSegment p initial base s [Discv5.SessionFind.RISCV64.childAccess
      (Discv5.Model.ByteEqual.RISCV64.observe (Discv5.SessionFind.RISCV64.target (findTarget base)) site s)] t ∧
      ObserveFrame p initial t := by
  let childBase := Discv5.SessionFind.RISCV64.target (findTarget base)
  let ip := childBase + BitVec.ofNat 64 site.offset
  let sequential := ip + BitVec.ofNat 64 site.encoding.width
  let prepared := put s .nextPC sequential
  let sem := executeScalar site.scalar
  let access := Discv5.SessionFind.RISCV64.childAccess (Discv5.Model.ByteEqual.RISCV64.observe childBase site s)
  have packet : Span (equalCode base) ip 4 :=
    code_span childBase (find_geometry entry).2.1 site.offset 4 (site_bounds member).1
  have baseEven : childBase.toNat % 2 = 0 := by
    dsimp only [childBase]
    rw [equal_target_nat entry]
    have := entry.aligned
    have := entry.below
    omega
  have even := aligned_offset childBase baseEven site.offset (site_bounds member).2.1
  have offStop : s.regs.get? .PC ≠ some (Discv5.LogDistance.RISCV64.link initial) := by
    rw [pc]
    intro same
    have origin : (equalCode base).Contains ip := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using packet 0 (by decide)
    exact entry.linkApart.1 (.inr (.inr (.inl (Option.some.inj same ▸ origin))))
  have original : Replay base (Discv5.LogDistance.RISCV64.link initial) s [access] t :=
    .next offStop (.find (.callee site member pc inside fetched decoded retired (.done _))) (.done _)
  have scalar : Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr = retireAction site.encoding.width sem := by
    unfold Discv5.Model.ByteEqual.RISCV64.retireDecoded retireAction sem
    rw [execute_scalar_of_site member]
    rfl
  obtain ⟨updated, next, effect, nextPc, rfl⟩ := invert_retire site.encoding.width sem pc (scalar ▸ retired)
  have preparedFrame := frame.put .nextPC sequential rfl
  have same : Discv5.SessionFind.RISCV64.childAccess (Discv5.Model.ByteEqual.RISCV64.observe childBase site prepared) = access :=
    congrArg Discv5.SessionFind.RISCV64.childAccess (compare_observe_prepared s childBase sequential site)
  obtain ⟨newFrame, transport⟩ := compare_scalar (compareBase := childBase) site entry preparedFrame (by rw [same]; exact granted)
    (compare_site_allowed member) effect
  refine ⟨.one original ?_, newFrame.put .PC next rfl⟩
  intro phys value peer
  let m := patchRAM s phys value
  have stable := patch_stable frame.1 peer value
  obtain ⟨compressed, pads⟩ := entry.platform.profile m stable.1
  have fetched' := fetch_transport entry frame peer value pc even packet (fun _ h => .inr (.inr (.inl h)))
    (fun stable a width size span => entry.platform.fetchRAM _ stable a width size (.inr (.inr (.inl span)))) fetched
  have decoded' := decoded_with_extensions m compressed pads member
  have retired' := make_retire site.encoding.width sem (s := m) pc (transport phys value peer) nextPc
  have sameAccess : Discv5.SessionFind.RISCV64.childAccess (Discv5.Model.ByteEqual.RISCV64.observe childBase site m) = access := rfl
  exact sameAccess ▸ .next offStop (.find (.callee site member pc inside fetched' decoded'
    (scalar.symm ▸ retired') (.done _))) (.done _)

theorem find_segment {p : Placement} {initial s t : Machine} {base : Address}
    {events : List Discv5.SessionFind.RISCV64.Access}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (run : Discv5.SessionFind.RISCV64.Replay (findTarget base) (findResume base) s events t)
    (granted : GrantedTrace p initial base events) (alignment : AlignedWords events) :
    PatchSegment p initial base s events t ∧ ObserveFrame p initial t := by
  induction run with
  | done s => exact ⟨.done _, frame⟩
  | caller site member pc inside fetched decoded retired _ ih =>
    obtain ⟨one, nextFrame⟩ := find_step_pair site entry frame member pc inside fetched decoded retired
      (granted _ (by simp)) (fun e member origin load => by
        rw [List.mem_singleton] at member
        subst e
        exact alignment _ (by simp) origin load)
    obtain ⟨rest, endFrame⟩ := ih nextFrame (fun e h => granted e (by simp [h]))
      (fun e h => alignment e (by simp [h]))
    exact ⟨one.append rest, endFrame⟩
  | callee site member pc inside fetched decoded retired _ ih =>
    obtain ⟨one, nextFrame⟩ := compare_step_pair site entry frame member pc inside fetched decoded retired
      (granted _ (by simp))
    obtain ⟨rest, endFrame⟩ := ih nextFrame (fun e h => granted e (by simp [h]))
      (fun e h => alignment e (by simp [h]))
    exact ⟨one.append rest, endFrame⟩

end Discv5.SessionPut.RISCV64
