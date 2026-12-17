import ImportedProofs.Discv5NodesPack.RISCV64Start

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {stop : Address} {u : Machine} {xs ys : List Access}

open Discv5.LogDistance.RISCV64 (Site)

private theorem same_instruction {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites)
    (eq : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have small {site : Site} (h : site ∈ sites) : site.offset < 2^64 := by
    have size := (image_site h).1.2
    change site.offset + site.encoding.width ≤ Image.riscv64.length at size
    have cap : Image.riscv64.length < 2^64 := by decide
    omega
  have off : a.offset = b.offset := by
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small ha),Nat.mod_eq_of_lt (small hb)] using h
  have distinct : (sites.map (·.offset)).Nodup := by decide +kernel
  have pair := List.pairwise_iff_getElem.mp (List.pairwise_map.mp distinct)
  obtain ⟨i,hi,ai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,bj⟩ := List.mem_iff_getElem.mp hb
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · have ne := pair i j hi hj lt
    rw [ai,bj] at ne
    exact False.elim (ne off)
  · subst j
    exact ai.symm.trans bj
  · have ne := pair j i hj hi gt
    rw [ai,bj] at ne
    exact False.elim (ne off.symm)

theorem BodyReplay.segment_unique (left : BodyReplay base stop s xs t)
    (right : BodyReplay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next site ha pc _ _ _ retired _ ih =>
    cases right with
    | done => simp at size
    | next other hb pc' _ _ _ retired' tail =>
      have eq := same_instruction ha hb (Option.some.inj (pc.symm.trans pc'))
      subst other
      rw [retired] at retired'
      cases retired'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

open Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Stable stack stackPointer pushState slotAddress snapshot savedGpr Frame)

structure ExitPlatform (p : Placement) (initial start : Machine) (base : Address) : Prop where
  ready : ∀ t, Bucket.RISCV64.Stable p start t → t.mem = start.mem → Ready p t base (link initial)
  user : start.regs.get? .cur_privilege = some .User
  readAddress : ∀ t, Bucket.RISCV64.Stable p start t → ∀ addr, (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Bucket.RISCV64.Stable p start t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  stackReadRam : ∀ t, Bucket.RISCV64.Stable p start t → ∀ a, Span (stack initial) a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  linkReg : initial.regs.get? .x1 = some (link initial)
  linkAligned : (link initial).toNat % 2 = 0

theorem restore_frame (entry : SaveEntry p initial base)
    (area : outer l = ⟨(stack initial).base,112⟩)
    (distinct : DistinctSlots p initial)
    (same : SameBytes (ramView p (pushState p initial base 13)) (ramView p s) (outer l))
    (platform : ExitPlatform p initial s base) : RestoreEntry p initial s base := by
  rw [area] at same
  refine ⟨platform.ready,platform.user,platform.readAddress,platform.dataProfile,platform.stackReadRam,
    ?_,platform.linkReg,platform.linkAligned⟩
  intro j hj
  have keep := same.word (8*j) (by change 8*j+8 ≤ 112; omega)
  rw [view_word,view_word] at keep
  exact keep.trans (saved_after (t := pushState p initial base 13) entry distinct (fun _ _ => rfl) j hj)

end Discv5.NodesPack.RISCV64
