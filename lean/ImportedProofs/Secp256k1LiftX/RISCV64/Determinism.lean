import ImportedProofs.Secp256k1LiftX.RISCV64.NativeReturn

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.RISCV64.Linked (Images)
open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)

private def instructionRegion (s : CPU) (r : Routine) : Region :=
  regionSlice (imageAt s) r.offset (byteLength r.bytes)

private theorem instruction_fits (r : Routine) : r.offset + byteLength r.bytes ≤ 0x11f8 := by
  have fit := child_fetch_fits r
  change _ ≤ 0x11f8
  omega

set_option maxRecDepth 24000 in
private theorem widths (r : Routine) :
    r.bytes.all (fun chunk => match r.decoder chunk with | some op => decide (0 < op.width) | none => true) = true := by
  cases r <;> decide +kernel

private theorem instruction_inside {s here : CPU} (c : EntryResources s) {r : Routine} {op}
    (fetched : (images s.pc).fetch r here = some op) : (instructionRegion s r).Contains here.pc := by
  unfold Images.fetch at fetched
  obtain ⟨insn, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
  let offset := (here.pc - (images s.pc).address r).toNat
  obtain ⟨site⟩ := (images s.pc).decoded_bytes parsed
  have present : site.bytes ∈ r.bytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have test := List.all_eq_true.mp (widths r) site.bytes present
  change (match (images s.pc).decoder r site.bytes with | some op => decide (0 < op.width) | none => true) = true at test
  rw [site.decoded] at test
  have pos : 0 < insn.width := of_decide_eq_true test
  have fit := (images s.pc).decode_extent parsed
  have inside : offset < (instructionRegion s r).bytes := by
    change offset + insn.width ≤ byteLength r.bytes at fit
    change offset < byteLength r.bytes
    omega
  have pc : here.pc = (instructionRegion s r).base + BitVec.ofNat 64 offset :=
    (address_reconstruct _ _).symm
  rw [pc]
  exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.imageRead.extent (instruction_fits r)) _ inside

set_option maxRecDepth 24000 in
private theorem fetch_disjoint {s : CPU} (c : EntryResources s) {a b : Routine} (ne : a ≠ b) :
    (instructionRegion s a).Disjoint (instructionRegion s b) := by
  have ordered : a.offset + byteLength a.bytes ≤ b.offset ∨
      b.offset + byteLength b.bytes ≤ a.offset := by
    cases a <;> cases b <;> first | exact (ne rfl).elim | decide +kernel
  unfold instructionRegion
  rcases ordered with before | after
  · exact regionSlices_disjoint _ _ _ _ _ c.imageRead.extent before (instruction_fits _)
  · intro p overlap
    exact regionSlices_disjoint _ _ _ _ _ c.imageRead.extent after (instruction_fits _) p overlap.symm

theorem unique_instruction {initial here : CPU} (c : EntryResources initial)
    {a b : Routine} {x y : Crypto.X25519.Invert.RISCV64.Op}
    (first : (images initial.pc).fetch a here = some x)
    (second : (images initial.pc).fetch b here = some y) : x = y := by
  have labels : a = b := by
    by_contra ne
    exact fetch_disjoint c ne here.pc
      ⟨instruction_inside c first, instruction_inside c second⟩
  subst b
  exact Option.some.inj (first.symm.trans second)

theorem first_return_prefix {initial start finish : CPU} (c : EntryResources initial)
    (stop : ¬ (imageAt initial).Contains (initial.reg 1))
    {events : List (List Access)} (complete : Replay (images initial.pc) start events finish)
    (ret : finish.pc = initial.reg 1) {observed : List (List Access)} {out : CPU}
    (observedPath : Replay (images initial.pc) start observed out) :
    observed <+: events ∧ (out.pc = initial.reg 1 → observed = events ∧ out = finish) := by
  induction complete generalizing observed out with
  | nil here =>
    cases observedPath with
    | nil => exact ⟨List.nil_prefix, fun _ => ⟨rfl, rfl⟩⟩
    | @step _ _ routine op _ fetched _ _ =>
      exact (stop (ret ▸ c.fetch_inside routine _ (fetch_inside (c.fetch_valid routine) fetched))).elim
  | @step here finish routine op tail fetched permitted rest ih =>
    cases observedPath with
    | nil =>
      refine ⟨List.nil_prefix, fun done => False.elim ?_⟩
      exact stop (done ▸ c.fetch_inside routine _ (fetch_inside (c.fetch_valid routine) fetched))
    | @step _ _ label instruction _ parsed _ suffix =>
      have one := unique_instruction c fetched parsed
      subst instruction
      obtain ⟨pre, endEqual⟩ := ih ret suffix
      obtain ⟨remaining, eq⟩ := pre
      exact ⟨⟨remaining, congrArg (_ :: ·) eq⟩,
        fun endPC => ⟨congrArg (_ :: ·) (endEqual endPC).1, (endEqual endPC).2⟩⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
