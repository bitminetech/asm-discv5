import ImportedProofs.Discv5ENRDecode.X86Replay

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)

inductive Special where
  | keyRow | valueRow | field | scan | prefix | suffix | udpPrefix | widen | keyPointer

def Special.offset : Special → Nat
  | .keyRow => 308
  | .valueRow => 444
  | .field => 451
  | .scan => 508
  | .prefix => 566
  | .suffix => 585
  | .udpPrefix => 657
  | .widen => 664
  | .keyPointer => 898

def Special.operation : Special → Extra
  | .keyRow | .valueRow => .stride
  | .field => .scale
  | .scan => .highest
  | .prefix | .udpPrefix => .first
  | .suffix => .second
  | .widen => .pack
  | .keyPointer => .offset

set_option maxRecDepth 12000 in
theorem Special.checked (x : Special) (layout : LinkLayout) :
    decodeAt layout x.offset = some x.operation.instr ∧
      x.offset + x.operation.instr.len ≤ Crypto.Keccak256.byteLength (chunks layout) ∧
      x.offset < 2 ^ 64 := by
  rw [decode_eq, size_eq]
  cases x <;> cases layout <;> decide +kernel

theorem Special.replay (x : Special) {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 x.offset) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grant : ∀ access ∈ x.operation.data s, ∀ p, Crypto.X86_64.DataByte access p →
      canonical p = true ∧ a.readable p) :
    LinkedReplay (family base layout) a s
      [(s.rip, x.operation.instr, x.operation.data s)] (step x.operation.instr s) := by
  obtain ⟨decoded, size, fit⟩ := x.checked layout
  have allowed : PermittedAccesses a s x.operation.instr (x.operation.data s) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, within, rfl⟩
      change i < x.operation.instr.len at within
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    · intro access member p touched
      have read := grant access member p touched
      have ro : access.write = false := by
        cases x <;> simp [Special.operation, Extra.data] at member <;> subst access <;> rfl
      simpa [ro] using read
  exact LinkedReplay.step (family := family base layout) (r := some x.operation)
    live (fetch_loaded image pc fit decoded) rfl rfl allowed (.nil _)

end Discv5.ENRDecode.X86_64
