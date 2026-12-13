import ImportedProofs.Secp256k1PublicKey.X86_64.Front
import Proofs.KzgFrFromBytes.X86Linked
import ImportedProofs.Secp256k1PointMul.X86_64.Replay
import ImportedProofs.Secp256k1PointAffine.X86_64.Replay

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsFpNeg.X86_64 (LocalForm local_memory_effect)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (localAccesses localAccesses_overlay)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform)

inductive Image where
  | wrapper
  | mul (image : Secp256k1PointMul.X86_64.Image)
  | affine (image : Secp256k1PointAffine.X86_64.Image)

def mulBase (base : Val) : Val := base + BitVec.ofNat 64 mulOffset
def affineBase (base : Val) : Val := base + BitVec.ofNat 64 affineOffset

private def mulFamily (base : Val) := Secp256k1PointMul.X86_64.familyAt (mulBase base)
private def affineFamily (base : Val) := Secp256k1PointAffine.X86_64.familyAt (affineBase base)

inductive WrapperForm (i : Instr) : Prop where
  | call (disp : Val) (eq : i = ⟨.call (.rel disp), 5⟩)
  | scalar (form : LocalForm i)

abbrev wrapperObserves := Crypto.BlsFpNeg.X86_64.localAccesses

private theorem wrapper_memory {i : Instr} (kind : WrapperForm i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : wrapperObserves s i = some data)
    (same : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases kind with
  | call disp eq =>
    subst i
    exact (LinkedForm.directCall disp rfl).memory_effect s m data live seen same
  | scalar form => exact local_memory_effect i s m data form live seen same

def familyAt (base : Val) : Family Image where
  bytes
    | .wrapper => instructions
    | .mul i => (mulFamily base).bytes i
    | .affine i => (affineFamily base).bytes i
  address
    | .wrapper => base
    | .mul i => (mulFamily base).address i
    | .affine i => (affineFamily base).address i
  decoder
    | .wrapper => decodeChunk
    | .mul i => (mulFamily base).decoder i
    | .affine i => (affineFamily base).decoder i
  form
    | .wrapper => WrapperForm
    | .mul i => (mulFamily base).form i
    | .affine i => (affineFamily base).form i
  observes
    | .wrapper => wrapperObserves
    | .mul i => (mulFamily base).observes i
    | .affine i => (affineFamily base).observes i
  observes_overlay := by
    intro r s m i
    cases r with
    | wrapper => exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i
    | mul image => exact (mulFamily base).observes_overlay image s m i
    | affine image => exact (affineFamily base).observes_overlay image s m i
  memory_effect := by
    intro r i kind s m data live seen same
    cases r with
    | wrapper => exact wrapper_memory kind s m data live seen same
    | mul image => exact (mulFamily base).memory_effect (r := image) kind s m data live seen same
    | affine image => exact (affineFamily base).memory_effect (r := image) kind s m data live seen same
  platform := by
    intro r i kind s live
    cases r with
    | wrapper =>
      cases kind with
      | call disp eq => exact linked_platform (.directCall disp eq) s live
      | scalar form => exact form.platform s live
    | mul image => exact (mulFamily base).platform (r := image) kind s live
    | affine image => exact (affineFamily base).platform (r := image) kind s live

theorem embed_mul {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (Secp256k1PointMul.X86_64.familyAt (mulBase base)) a s events t) :
    LinkedReplay (familyAt base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i op events data live fetch form obs grant _ ih =>
    exact LinkedReplay.step (family := familyAt base) (r := Image.mul i) live fetch form obs grant ih

theorem embed_affine {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (Secp256k1PointAffine.X86_64.familyAt (affineBase base)) a s events t) :
    LinkedReplay (familyAt base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i op events data live fetch form obs grant _ ih =>
    exact LinkedReplay.step (family := familyAt base) (r := Image.affine i) live fetch form obs grant ih

def mulBranch : Instr := ⟨.call (.rel 0x128d#64), 5⟩
def affineBranch : Instr := ⟨.call (.rel 0x1d58#64), 5⟩

theorem call_decoding : decodeAt mulCall = some mulBranch ∧ decodeAt affineCall = some affineBranch := by
  decide +kernel

private theorem wrapper_size : Crypto.Keccak256.byteLength instructions = 408 := by decide +kernel

theorem call_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {disp : Val}
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (live : s.ms = none) (bound : off < 2 ^ 64) (fits : off + 5 ≤ 408)
    (decoded : decodeAt off = some ⟨.call (.rel disp), 5⟩)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt base) a s
      [(s.rip, ⟨.call (.rel disp), 5⟩, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step ⟨.call (.rel disp), 5⟩ s) := by
  have fetched := fetch_loaded code pc bound decoded
  refine LinkedReplay.step (family := familyAt base) (r := Image.wrapper) live fetched (.call disp rfl) rfl
    ⟨?_, ?_⟩ (.nil _)
  · rintro p ⟨j, len, rfl⟩
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.code _ (by rw [wrapper_size]; change j < 5 at len; omega)
  · intro access occurs p hit
    obtain rfl := List.mem_singleton.mp occurs
    exact slot p hit

theorem mul_branch (base : Val) (s : Cpu) (pc : s.rip = base + BitVec.ofNat 64 mulCall)
    (live : s.ms = none) (target : canonical (mulBase base) = true) :
    step mulBranch s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x113#64)
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        rip := mulBase base} := by
  have hits : s.rip + 5#64 + 0x128d#64 = mulBase base := by
    rw [pc]
    simp [mulBase, mulCall, mulOffset, BitVec.add_assoc]
  unfold mulBranch
  rw [step_call_rel _ live (hits.symm ▸ target), hits, pc]
  simp [mulCall, BitVec.add_assoc]

theorem affine_branch (base : Val) (s : Cpu) (pc : s.rip = base + BitVec.ofNat 64 affineCall)
    (live : s.ms = none) (target : canonical (affineBase base) = true) :
    step affineBranch s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x128#64)
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        rip := affineBase base} := by
  have hits : s.rip + 5#64 + 0x1d58#64 = affineBase base := by
    rw [pc]
    simp [affineBase, affineCall, affineOffset, BitVec.add_assoc]
  unfold affineBranch
  rw [step_call_rel _ live (hits.symm ▸ target), hits, pc]
  simp [affineCall, BitVec.add_assoc]

end Discv5.Imported.Secp256k1PublicKey.X86_64
