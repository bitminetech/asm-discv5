import ImportedProofs.Discv5ENRDecode.ARM64CheckLoan
import ImportedProofs.Discv5ENRDecode.ARM64CheckLinked
import ImportedProofs.Discv5ENRDecode.VerifyReference

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.ARM64.Imported (caller_outside_delta)
open Discv5.IDVerify.Supplier (rawInput rawResult raw_memory result)
open Discv5.Imported.Secp256k1Verify (Result reference inputOfBytes)

def entryInput (s : State) :=
  let x := rawInput s.mem (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
  inputOfBytes x.1 x.2.1 x.2.2

theorem value_eq (s : State) : result (expected s) = reference (entryInput s) :=
  raw_memory _ _ _ _

theorem entry_staged (s : State) : entryInput (staged s) = entryInput s := by
  have mem : (staged s).mem = eagerOn (paint s) s.mem := rfl
  have regs (r : Reg) : (staged s).readReg64 r = s.readReg64 r := by cases r <;> rfl
  simp only [entryInput,rawInput,AES128GHASH.RV64.octets,mem,regs,eagerOn_read8]

structure Returned (s t : State) (answer : Result) : Prop where
  continuation : t.pc = s.readReg64 .lr
  stackRestored : t.sp = s.sp
  live : t.status = .Running
  status : t.readReg64 .x0 = BitVec.ofNat 64 answer.status
  abiSaved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  resultWord : ∀ valid, answer = .checked valid →
    t.mem.read64 (s.readReg64 .x3) = if valid then 1 else 0
  frame : ∀ p, ¬ (privateStack s).Contains p → ¬ (resultBuffer s).Contains p →
    t.mem.cells p = s.mem.cells p

attribute [local irreducible] expected reference entryInput

theorem returned (z : Site b s) (path : VerifyPath b s es t) :
    Returned s t (reference (entryInput s)) := by
  obtain ⟨u,h,same⟩ := path.result
  rw [← value_eq]
  refine ⟨h.pc,h.stack,h.live,?_,h.saved,?_,?_⟩
  · rw [h.status]
    cases expected s <;> rfl
  · intro valid eq
    rw [h.memory]
    cases e : expected s with
    | none => rw [e] at eq; cases eq
    | some b =>
      rw [e] at eq
      cases eq
      rw [Verify.answer_read]
      rfl
  · intro a hs ho
    rw [h.memory,Verify.answer_away _ (s.readReg64 .x3) _ _ (caller_outside_delta _ z.access.result.toReadable.valid a ho)]
    exact (same a (fun hit => hs (z.access.work_in a hit))).trans
      (framed_outside z.launch.initial _ (fun hit => hs (z.access.frame_in a hit)))

theorem Returned.transfer {answer : Result}
    (r : Returned (staged s) (t.setMem (eagerOn (paint s) t.mem)) answer) :
    Returned s t answer := by
  refine ⟨r.continuation,r.stackRestored,r.live,r.status,r.abiSaved,?_,?_⟩
  · intro valid eq
    have v := r.resultWord valid eq
    change (eagerOn (paint s) t.mem).read64 (s.readReg64 .x3) = _ at v
    simpa only [Memory.read64,eagerOn_read8] using v
  · intro a hs ho
    have eq := r.frame a hs ho
    change (eagerOn (paint s) t.mem).cells a = (eagerOn (paint s) s.mem).cells a at eq
    have clean : paint s a = false := markMutable_clear hs ho
    simpa only [eagerOn_cells (.inl clean)] using eq

end Discv5.ENRDecode.ARM64.Check
