import ImportedProofs.Discv5ENRDecode.ARM64CheckImages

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

open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Loan (s : State) : Prop where
  live : s.status = .Running
  room : 1856 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  input : (s.readReg64 .x0).toNat % 8 = 0
  output : (s.readReg64 .x3).toNat % 8 = 0
  stack : MutableMapping s.mem (privateStack s)
  key : Readable s.mem (keyBuffer s)
  hash : Readable s.mem (messageBuffer s)
  sig : Readable s.mem (signatureBuffer s)
  dest : MutableMapping s.mem (resultBuffer s)
  stackInput : (privateStack s).Disjoint (keyBuffer s)
  stackHash : (privateStack s).Disjoint (messageBuffer s)
  stackSignature : (privateStack s).Disjoint (signatureBuffer s)
  stackOutput : (privateStack s).Disjoint (resultBuffer s)
  stackCode : (privateStack s).Disjoint (region s.pc)
  outputInput : (resultBuffer s).Disjoint (keyBuffer s)
  outputHash : (resultBuffer s).Disjoint (messageBuffer s)
  outputSignature : (resultBuffer s).Disjoint (signatureBuffer s)
  outputCode : (resultBuffer s).Disjoint (region s.pc)
  code : Images s.pc (s.readReg64 .lr) s.mem

def paint (s : State) := markMutable (privateStack s) (resultBuffer s)
def staged (s : State) := s.setMem (eagerOn (paint s) s.mem)

theorem clear {r : Region} (stack : (privateStack s).Disjoint r)
    (out : (resultBuffer s).Disjoint r) (a : BitVec 64) (ha : r.Contains a) :
    paint s a = false :=
  markMutable_clear (fun x => stack a ⟨x,ha⟩) (fun x => out a ⟨x,ha⟩)

theorem Loan.geometry (h : Loan s) : Geometry (staged s) := by
  have room := h.room
  have slot : Verify.Space (localSP s) 928 := by
    unfold localSP
    refine ⟨?_,?_,stackRegion_aligned _ 928 h.aligned (by decide) (by omega)⟩ <;>
      rw [BitVec.toNat_sub_of_le (by change 928 ≤ s.sp.toNat; omega)] <;>
      simp only [BitVec.toNat_ofNat] <;> omega
  exact ⟨room,h.aligned,slot,h.stackInput,h.stackHash,h.stackSignature,h.stackOutput,
    fun a m => h.outputInput a ⟨m.2,m.1⟩,fun a m => h.outputHash a ⟨m.2,m.1⟩,
    fun a m => h.outputSignature a ⟨m.2,m.1⟩⟩

theorem Loan.code_staged (h : Loan s) : Images s.pc (s.readReg64 .lr) (staged s).mem :=
  h.code.transfer (fun a ha => eagerOn_cells (.inl (clear h.stackCode h.outputCode a ha)))

theorem Loan.site (h : Loan s) : Site s.pc (staged s) := by
  have a : Access (staged s) :=
    ⟨h.stack.staged (paint := paint s) (fun _ ha => markMutable_true.mpr (.inl ha)),
      Readable.staged h.key (clear h.stackInput h.outputInput),
      Readable.staged h.hash (clear h.stackHash h.outputHash),
      Readable.staged h.sig (clear h.stackSignature h.outputSignature),
      h.dest.staged (paint := paint s) (fun _ ha => markMutable_true.mpr (.inr ha))⟩
  have loaded := h.code_staged.loaded
  have init := a.initial (base := s.pc) h.geometry rfl h.live
  have v := h.code.reading.valid
  exact ⟨a,h.geometry,loaded,⟨init,loaded.code .wrapper trivial⟩,v,h.code.aligned,h.input,h.output,
    h.stackCode,a.grants h.geometry init loaded h.code_staged.table.toLiterals
      (fun _ hit => h.stackCode _ ⟨hit.1,table_inside v hit.2⟩)⟩

theorem unmarked {r : Region} (valid : r.Valid) (stack : (privateStack s).Disjoint r)
    (out : (resultBuffer s).Disjoint r) : availableSpan (paint s) (fun _ => False) r.base r.bytes := by
  intro i fit marked
  have eq := clear stack out _ (caller_region_contains_offset _ valid i fit)
  exact Bool.false_ne_true (eq.symm.trans marked)

theorem Loan.data (h : Loan s) : Data (paint s) (fun _ => False) s.pc (staged s) := by
  exact ⟨unmarked h.key.valid h.stackInput h.outputInput,
    unmarked h.code.loaded.table.valid (fun a hit => h.stackCode a ⟨hit.1,table_inside h.code.reading.valid hit.2⟩)
      (fun a hit => h.outputCode a ⟨hit.1,table_inside h.code.reading.valid hit.2⟩),
    unmarked h.sig.valid h.stackSignature h.outputSignature,
    unmarked h.hash.valid h.stackHash h.outputHash⟩

end Discv5.ENRDecode.ARM64.Check
