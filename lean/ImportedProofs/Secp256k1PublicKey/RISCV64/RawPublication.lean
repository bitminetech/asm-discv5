import ImportedProofs.Secp256k1PublicKey.RISCV64.OutputPointer
import ImportedProofs.Secp256k1PublicKey.RISCV64.RawAffineResources

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta cells_write8_outside)
open Crypto.X25519.Invert.RISCV64 (execute)
open Secp256k1PointDouble.RISCV64 (savedMemory savedBase savedWords restore_memory)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)
open Secp256k1PointAffine.RISCV64 (callStack callOutput)

structure OutputPool (s : CPU) : Prop where
  extent : (outputArea s).Valid
  write : ∀ p, (outputArea s).Contains p → s.mem.canWrite p 1 = true
  stackAway : (fullStack s).Disjoint (outputArea s)
  scalarAway : (scalarRegion s).Disjoint (outputArea s)

theorem affine_stack_slice {base : Addr} {s t : CPU} (h : MultiplyResources base s)
    (mul : ActualMulReturned (mulEntry s) t) :
    callStack (enterAffine t) = regionSlice (fullStack s) 608 384 := by
  have sp := (affine_entry_effect (mul_return_pc h mul)).2.2.1
  unfold callStack Crypto.HMACSHA256.stackRegion regionSlice fullStack
  rw [sp, mul_return_stack h mul]
  apply congrArg (fun a => Region.mk a 384)
  bv_omega

theorem affine_output_slice {base : Addr} {s t : CPU} (h : MultiplyResources base s)
    (mul : ActualMulReturned (mulEntry s) t) :
    callOutput (enterAffine t) = regionSlice (fullStack s) 1216 64 := by
  have dst := (affine_entry_effect (mul_return_pc h mul)).2.2.2.1
  unfold callOutput regionSlice fullStack
  rw [dst, mul_return_stack h mul]
  apply congrArg (fun a => Region.mk a 64)
  bv_omega

theorem published_frame {s t : CPU} (output : OutputPool s) (dst : t.reg 18 = s.reg 11)
    (p : Addr) (outside : ¬(outputArea s).Contains p) : (published t).mem.cells p = t.mem.cells p := by
  have next := (publish_effect t).memory
  rw [next]
  have slice : (regionSlice (outputArea s) 1 32).Valid :=
    regionSlice_valid _ _ _ output.extent (by change 33 ≤ 33; decide)
  have off := caller_outside_delta _ slice p (fun inside =>
    outside (regionSlice_inside _ _ _ output.extent (by change 33 ≤ 33; decide) _ inside))
  change 32 ≤ (p - (s.reg 11 + 1#64)).toNat at off
  unfold writeLimbs Crypto.P256.ModAdd.ARM64.wordAt
  rw [writeWords_outside _ _ _ 4 _ (by rw [dst]; exact off)]
  unfold taggedMemory
  apply cells_write8_outside
  intro eq
  apply outside
  rw [eq,dst]
  simpa only [BitVec.add_zero] using caller_region_contains_offset _ output.extent 0 (by change 0 < 33; decide)

theorem affine_complete_progress {base : Addr} {s t u : CPU}
    (entry : EntryGrants base s) (mulRes : MultiplyResources base s)
    {mEvents aEvents : List (List Access)}
    (mRun : Replay (mulFamily base) (mulEntry s) mEvents t)
    (mResult : ActualMulReturned (mulEntry s) t)
    (aRun : Replay (affineFamily base) (enterAffine t) aEvents u) (aResult : AffineResult (enterAffine t) u) :
    MemoryProgress s u := by
  have before := affine_progress entry.stack mulRes mRun mResult
  apply before.after_replay aRun
  intro p away
  exact aResult.frame p (fun hit => away (contains_sub entry.stack (affine_stack_slice mulRes mResult)
    (by decide : 608 + 384 ≤ 1392) _ hit)) (fun hit => away
    (contains_sub entry.stack (affine_output_slice mulRes mResult) (by decide : 1216 + 64 ≤ 1392) _ hit))

def returnState (s : CPU) := executeWrapper successExitOps s

structure PublishedResources (base : Addr) (entry s : CPU) : Prop where
  certified : WrapperCertified base s successExitOps
  output : s.reg 18 = entry.reg 11
  stack : s.reg 2 = entry.reg 2 - 400#64
  extent : (⟨s.reg 2 + 224#64, 32⟩ : Region).Valid
  separate : ¬ (⟨s.reg 2 + 224#64, 32⟩ : Region).Contains (s.reg 18)
  saved : ∀ slot ∈ frameSlots,
    (published s).mem.read64 (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) = entry.reg slot.register
  frame : ∀ p, ¬(fullStack entry).Contains p → ¬(outputArea entry).Contains p →
    (returnState s).mem.cells p = entry.mem.cells p

set_option maxRecDepth 24000 in
set_option maxHeartbeats 13000000 in
theorem admit_publication {base : Addr} {s t u : CPU} {mEvents aEvents : List (List Access)}
    (entry : EntryGrants base s) (out : OutputPool s)
    (mul : MultiplyResources base s)
    (mRun : Replay (mulFamily base) (mulEntry s) mEvents t)
    (mResult : ActualMulReturned (mulEntry s) t)
    (aRun : Replay (affineFamily base) (enterAffine t) aEvents u)
    (aResult : AffineResult (enterAffine t) u)
    (outputPointer : (mulEntry s).reg 18 = s.reg 11)
    (textExtent : (⟨base, Crypto.Keccak256.byteLength instructions + 2⟩ : Region).Valid)
    (textAway : (fullStack s).Disjoint ⟨base, Crypto.Keccak256.byteLength instructions + 2⟩) :
    PublishedResources base s u := by
  have affineAt := affine_entry_effect (mul_return_pc mul mResult)
  have sp : u.reg 2 = s.reg 2 - 400#64 := aResult.sp.trans (affineAt.2.2.1.trans (mul_return_stack mul mResult))
  have pc : u.pc = base + 0x220#64 := aResult.pc.trans affineAt.2.1
  have outAt : u.reg 18 = s.reg 11 := (child_outputs mResult aResult).trans outputPointer
  have progress := affine_complete_progress entry mul mRun mResult aRun aResult
  have read := progress.readable (entry.stack.subRead (by decide : 0 + 1392 ≤ 1392) (by decide : 0 % 8 = 0))
  have window (off : Nat) (mod : off % 8 = 0) (fit : off + 8 ≤ 400) :
      (Access.read (u.reg 2 + BitVec.ofNat 64 off) .double).permitted u.mem = true := by
    rw [sp, frame_window]
    have granted := read.window (992 + off) (by omega) (by change _ ≤ 1392; omega)
    simpa [regionSlice] using granted
  have allowed : PublicationAccess u := by
    refine ⟨window 256 (by decide) (by decide), ?_, ?_, ?_⟩
    · intro i fit
      rw [← show BitVec.ofNat 64 224 = 224#64 from rfl, ← BitVec.ofNat_add]
      exact window (224 + 8 * i) (by omega) (by omega)
    · intro i fit
      rw [outAt]
      apply progress.grants
      have byte := out.write _ (caller_region_contains_offset _ out.extent i fit)
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using byte
    · intro i fit
      exact window (288 + 8 * i) (by omega) (by omega)
  have text : TextAdmission base u := by
    refine ⟨?_, ?_, entry.text.aligned, progress.exec entry.text.executable⟩
    · intro i fit
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (progress.frame _
        (fun hx => textAway _ ⟨hx, caller_region_contains_offset _ textExtent i (by change _ < Crypto.Keccak256.byteLength instructions + 2; omega)⟩)))).trans (entry.text.loaded i fit)
    · intro i fit
      rw [progress.perms]
      exact entry.text.readOnly i fit
  have savedCells (p : Addr) (here : (savedRegion s).Contains p) :
      (published u).mem.cells p = (savedMemory s).cells p := by
    have saved := contains_sub entry.stack (saved_slice s) (by decide : 1280 + 104 ≤ 1392) _ here
    have outside {r : Region} {off n : Nat} (sub : r = regionSlice (fullStack s) off n)
        (sep : off + n ≤ 1280) : ¬r.Contains p := by
      intro hit
      have disjoint := regionSlices_disjoint _ _ _ _ _ entry.stack.valid sep (by decide : 1280 + 104 ≤ 1392)
      exact disjoint p ⟨sub ▸ hit, saved_slice s ▸ here⟩
    exact (published_frame out outAt p (fun hit => out.stackAway p ⟨saved,hit⟩)).trans
      ((aResult.frame p (outside (affine_stack_slice mul mResult) (by decide))
        (outside (affine_output_slice mul mResult) (by decide))).trans
      ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) affineAt.2.2.2.2.2).trans
      ((mResult.frame p (outside (mul_stack_slice mul) (by decide))
        (outside (mul_output_slice mul) (by decide))).trans (mul.savedMem p here))))
  have xs : (⟨u.reg 2 + 224#64, 32⟩ : Region) = regionSlice (fullStack s) 1216 32 := by
    unfold regionSlice fullStack
    rw [sp]
    apply congrArg (fun a => Region.mk a 32)
    bv_omega
  refine ⟨allowed.certified text pc,outAt,sp,?_ , ?_, ?_, ?_⟩
  · rw [xs]
    exact regionSlice_valid _ _ _ entry.stack.valid (by decide : 1216 + 32 ≤ 1392)
  · intro hit
    apply out.stackAway (u.reg 18) ⟨contains_sub entry.stack xs (by decide : 1216 + 32 ≤ 1392) _ hit,?_⟩
    rw [outAt]
    simpa only [BitVec.add_zero] using caller_region_contains_offset _ out.extent 0 (by change 0 < 33; decide)
  · intro slot hit
    have slots : ∀ slot ∈ frameSlots, slot.index < 13 ∧ frameSlot slot.index = slot := by decide +kernel
    obtain ⟨fit,key⟩ := slots slot hit
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
    change (published u).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * slot.index)) = _
    have same : (published u).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * slot.index)) =
        (savedMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * slot.index)) := by
      apply Secp256k1PointAffine.RISCV64.read64_agree
      intro i hi
      apply savedCells
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ entry.rejection.entry.savedValid _ (by change _ < 104; omega)
    rw [same, savedMemory, writeWords_word _ _ _ 13 _ fit (by decide), savedWords, key]
  · intro p stackAway outAway
    have endMem : (returnState u).mem = (published u).mem := by
      unfold returnState successExitOps
      rw [executeWrapper_append, core_execution]
      exact restore_memory (published u)
    rw [endMem]
    exact (published_frame out outAt p outAway).trans (progress.frame p stackAway)

end Discv5.Imported.Secp256k1PublicKey.RISCV64
