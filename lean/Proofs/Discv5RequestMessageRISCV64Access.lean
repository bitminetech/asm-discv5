import Models.Discv5RequestMessageRISCV64Contract
import Proofs.Discv5RequestMessageRISCV64Branches
import Proofs.Discv5RequestMessageRISCV64Geometry

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site granulesAt)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def ReadLoans (s : Machine) (p : Placement) : List Region :=
  inputs p s ++ [stack s, nested s, temporary s]

def BodyData (p : Placement) (s : Machine) (site : Site) (addr : Address) : Prop :=
  match site.scalar with
  | .LOAD (_, _, _, _, width) => ∃ r ∈ ReadLoans s p, Span r addr width
  | .STORE (_, _, _, width) => ∃ r ∈ owned s, Span r addr width
  | _ => True

theorem caller_site_granted {p : Placement} {s : Machine} {base addr : Address} {site : Site}
    (entry : Entry p s base) (member : site ∈ sites) (data : BodyData p s site addr) :
    Granted p s base (MsgFinish.RISCV64.observe (base + BitVec.ofNat 64 site.offset) site addr) := by
  let ip := base + BitVec.ofNat 64 site.offset
  obtain ⟨even, bound, four⟩ := geometry member
  change site.offset + 2 ≤ 182 at bound
  have valid := entry.codeValid (callerCode base) (by simp [code])
  have ipNat : ip.toNat = base.toNat + site.offset := by
    have b : base.toNat + 184 ≤ 2^64 := valid
    simp only [ip, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show site.offset < 2^64 by omega), Nat.mod_eq_of_lt (show base.toNat + site.offset < 2^64 by omega)]
  have pcIn : (callerCode base).Contains ip := by
    have span := body_span valid (off := site.offset) (width := 1) (by omega)
    simpa only [ip, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
  have bundle (a : Address) (inside : (callerCode base).Contains a) :
      inRegion (code base) a ∧ p.executable a ∧ p.ordinary (p.physical a) := by
    have located : inRegion (code base) a := ⟨callerCode base, by simp [code], inside⟩
    exact ⟨located, entry.platform.execGrant a located, entry.platform.codeOrdinary a located⟩
  refine ⟨⟨callerCode base, by simp [code], pcIn⟩, ?_, ?_, ?_⟩
  · change ∀ f ∈ granulesAt ip site.encoding, _
    intro f seen
    have two : Span (callerCode base) ip 2 := body_span valid (by omega)
    have upper : ip + 2#64 = base + BitVec.ofNat 64 (site.offset + 2) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    unfold granulesAt at seen
    split at seen
    · rename_i aligned
      have ipAligned : ip.toNat % 4 = 0 := by
        rw [word_aligned_of_toNat] at aligned
        exact of_decide_eq_true aligned
      have a := entry.alignment
      have offAligned : site.offset % 4 = 0 := by omega
      have full : Span (callerCode base) ip 4 := body_span valid (four (.inl offAligned))
      have which : f = (ip, 4) := by simpa using seen
      subst f
      exact fun i hi => bundle _ (full i hi)
    · cases enc : site.encoding with
      | compressed _ =>
        simp only [enc, List.mem_singleton] at seen
        subst f
        exact fun i hi => bundle _ (two i hi)
      | base word =>
        simp only [enc, List.mem_cons, List.mem_singleton] at seen
        rcases seen with eq | eq
        · subst f
          exact fun i hi => bundle _ (two i hi)
        · have which := eq.resolve_right List.not_mem_nil
          subst f
          have width : site.encoding.width = 4 := by rw [enc]; rfl
          have full : Span (callerCode base) (ip + 2#64) 2 := by
            rw [upper]
            exact body_span valid (by have h := four (.inr width); omega)
          exact fun i hi => bundle _ (full i hi)
  · intro a n reads i inside
    unfold BodyData at data
    change (match site.scalar with | .LOAD (_, _, _, _, width) => some (addr, width) | _ => none) = some (a, n) at reads
    cases scalar : site.scalar <;> simp [scalar] at reads data
    obtain ⟨rfl, rfl⟩ := reads
    obtain ⟨r, member, fits⟩ := data
    have readable : inRegion (ReadLoans s p) (addr + BitVec.ofNat 64 i) := ⟨r, member, fits i inside⟩
    have rSafe : inRegion (inputs p s ++ owned s) (addr + BitVec.ofNat 64 i) := by
      refine ⟨r, ?_, fits i inside⟩
      rcases List.mem_append.mp member with input | owned
      · exact List.mem_append_left _ input
      · exact List.mem_append_right _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at owned
          rcases owned with rfl | rfl | rfl <;> simp [Discv5.RequestMessage.RISCV64.owned])
    refine ⟨rSafe, entry.platform.readGrant _ readable, ?_⟩
    obtain ⟨region, member, hit⟩ := rSafe
    rcases List.mem_append.mp member with input | owned
    · exact entry.platform.inputOrdinary _ ⟨region, input, hit⟩
    · exact entry.platform.ownedOrdinary _ ⟨region, owned, hit⟩
  · intro a n writes i inside
    unfold BodyData at data
    change (match site.scalar with | .STORE (_, _, _, width) => some (addr, width) | _ => none) = some (a, n) at writes
    cases scalar : site.scalar <;> simp [scalar] at writes data
    obtain ⟨rfl, rfl⟩ := writes
    obtain ⟨r, member, fits⟩ := data
    have writable : inRegion (owned s) (addr + BitVec.ofNat 64 i) := ⟨r, member, fits i inside⟩
    exact ⟨writable, entry.platform.writeGrant _ writable, entry.platform.ownedOrdinary _ writable⟩

def TraceGranted (p : Placement) (s : Machine) (base : Address) (trace : List Access) : Prop :=
  ∀ e ∈ trace, Granted p s base e

theorem TraceGranted.append {p : Placement} {s : Machine} {base : Address} {first last : List Access}
    (a : TraceGranted p s base first) (b : TraceGranted p s base last) :
    TraceGranted p s base (first ++ last) := by
  intro e seen
  rcases List.mem_append.mp seen with x | x
  · exact a e x
  · exact b e x

theorem exec_granted {p : Placement} {s : Machine} {base a : Address} (entry : Entry p s base)
    (present : inRegion (code base) a) :
    inRegion (code base) a ∧ p.executable a ∧ p.ordinary (p.physical a) :=
  ⟨present, entry.platform.execGrant a present, entry.platform.codeOrdinary a present⟩

theorem work_granted {p : Placement} {s : Machine} {base a : Address} (entry : Entry p s base)
    (present : inRegion (owned s) a) :
    inRegion (owned s) a ∧ p.writable a ∧ p.ordinary (p.physical a) :=
  ⟨present, entry.platform.writeGrant a present, entry.platform.ownedOrdinary a present⟩

theorem event_granted {p : Placement} {s : Machine} {base a : Address} (entry : Entry p s base)
    (i : Fin 71) (data : BodyData p s (siteAt i) a) :
    Granted p s base (MsgFinish.RISCV64.observe (sitePC base i) (siteAt i) a) :=
  caller_site_granted entry (site_mem i) data

theorem singleWriteSpan {r : Region} {a : Address} (inside : r.Contains a) : Span r a 1 := by
  intro i fit
  have zero : i = 0 := by omega
  subst i
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside

end Discv5.RequestMessage.RISCV64
