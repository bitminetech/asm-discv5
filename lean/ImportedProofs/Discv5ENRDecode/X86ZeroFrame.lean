import ImportedProofs.Discv5ENRDecode.X86ZeroResult

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Baseline (Region)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {events}

def savedWindow (s : Cpu) : Region := ⟨savedBase s, 56⟩

theorem clear_memory (h : EntryRights base layout a s) :
    (clearCall base layout s).mem =
    (execute Discv5.ENRDecode.X86_64.entry s).mem.writeSize .q (callSlot s) (base + 55#64) := by
  change (execute Discv5.ENRDecode.X86_64.entry s).mem.writeSize .q
    ((clearSetup (checkedState s)).regs.get .rsp - 8#64) (base + 55#64) = _
  rw [h.clear_stack]

theorem Cleared.keeps (run : Cleared base layout a s t events) (h : ClearRights base layout a s)
    (p : Val) (output : ¬(clearOutput s).Contains p) (link : ¬(clearLink s).Contains p) :
    t.mem.read p = (execute Discv5.ENRDecode.X86_64.entry s).mem.read p := by
  rw [run.outside p output, clear_memory h.toEntryRights]
  apply writeN_outside
  rintro i bound rfl
  exact link (offset_in h.linkValid bound)

theorem Cleared.initial (run : Cleared base layout a s t events) (h : ClearRights base layout a s)
    (p : Val) (output : ¬(clearOutput s).Contains p) (link : ¬(clearLink s).Contains p)
    (saved : 48 ≤ (p - savedBase s).toNat) : t.mem.read p = s.mem.read p :=
  (run.keeps h p output link).trans (entered_frame_keeps s h.live p saved)

theorem Cleared.frame (run : Cleared base layout a s t events) (h : ClearRights base layout a s)
    (valid : (savedWindow s).Valid) (apart : (savedWindow s).Disjoint (clearOutput s))
    (separate : (savedWindow s).Disjoint (clearLink s)) : Frame s t := by
  have word (j : Nat) (fit : j + 8 ≤ 56) :
      t.mem.readSize .q (savedBase s + BitVec.ofNat 64 j) =
        (execute Discv5.ENRDecode.X86_64.entry s).mem.readSize .q (savedBase s + BitVec.ofNat 64 j) := by
    apply Mem.readN_congr
    intro i inside
    change i < 8 at inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have held := offset_in valid (i := j + i) (by change j + i < 56; omega)
    exact run.keeps h _ (apart _ held) (separate _ held)
  refine ⟨run.live, run.stack, ?_, ?_⟩
  · have last := word 48 (by decide)
    rw [show savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp by
      rw [savedBase]; exact BitVec.sub_add_cancel _ _] at last
    exact last.trans (entered_return_slot s h.live)
  · intro i
    have fit : ∀ k : Fin 6, savedOffset k + 8 ≤ 56 := by decide +kernel
    exact (word _ (fit i)).trans (entered_saved_slots s h.live i)

theorem Cleared.image (run : Cleared base layout a s t events) (h : ClearRights base layout a s) :
    loaded (chunks layout) base t := by
  have image := run.replay.keeps_code ⟨h.code.code, h.code.separate⟩ h.image
  intro i inside
  have outside : ¬(clearOutput s).Contains (base + BitVec.ofNat 64 i) :=
    fun member => h.code.separate _ (h.code.code _ inside).2 (h.outputGranted _ member).1
  exact (congrArg UInt8.ofBitVec (run.outside _ outside)).trans (image _ inside)

end Discv5.ENRDecode.X86_64
