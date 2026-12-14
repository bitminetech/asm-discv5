import ImportedProofs.Discv5ENRDecode.X86ScanMemory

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

open Rlp.Reference (Record recordAt)
open Discv5.Bucket.X86_64 (read_write_word)

structure ScanState (s t : Cpu) (a : Authority) (off : Nat) (wire : ByteArray)
    (rows : Array Record) : Prop extends AtRoot s t rows where
  payload : t.regs.get .r13 = dataBase s off
  bytes : Payload a t.mem (dataBase s off) wire
  signature : localRead s t.mem 40 = rowPtr s 1
  seq : (outputRead s t.mem 72).toNat = sequenceNumber wire rows

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem scan_saved (s : Cpu) (m : Mem) (v : Val) {j : Nat} (fit : j + 8 ≤ 56) :
    (scanMemory s m v).readSize .q (savedBase s + BitVec.ofNat 64 j) =
      (outputWrite s m 72 v).readSize .q (savedBase s + BitVec.ofNat 64 j) := by
  unfold scanMemory
  rw [local_saved_word _ _ (by decide : 24 + 8 ≤ 56) fit,
      local_saved_word _ _ (by decide : 16 + 8 ≤ 56) fit,
      local_saved_word _ _ (by decide : 8 + 8 ≤ 56) fit]

theorem SequenceReady.init (r : SequenceReady s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire) :
    ScanState s (initPairs t) a off wire rows := by
  let mem := outputWrite s t.mem 72 t.regs.rax
  have write : ChangesOnly t.mem mem (outputBase s + BitVec.ofNat 64 72) 8 := changes_word _ _ _
  obtain ⟨keep, input⟩ := write.output h o (by decide)
  have hseq : Unchanged mem (scanMemory s t.mem t.regs.rax) (outputBase s) 3208 :=
    ((local_output o h.outputValid (by decide : 8 + 8 ≤ 56)).trans
      (local_output o h.outputValid (by decide : 16 + 8 ≤ 56))).trans
      (local_output o h.outputValid (by decide : 24 + 8 ≤ 56))
  have regs : ParseRegisters s (initPairs t) :=
    ⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩
  have preserved (j : Nat) (fit : j + 8 ≤ 56) :
      (initPairs t).mem.readSize .q (savedBase s + BitVec.ofNat 64 j) =
        t.mem.readSize .q (savedBase s + BitVec.ofNat 64 j) := by
    rw [init_memory r.regs, scan_saved _ _ _ fit]
    exact keep.saved.word fit
  have frame : Frame s (initPairs t) := by
    refine ⟨regs.live, regs.stack, ?_, ?_⟩
    · have link := preserved 48 (by decide)
      rw [show savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp by
        rw [savedBase]; exact BitVec.sub_add_cancel _ _] at link
      exact link.trans r.frame.link
    · intro i
      have fit : ∀ k : Fin 6, savedOffset k + 8 ≤ 56 := by decide +kernel
      exact (preserved _ (fit i)).trans (r.frame.saved i)
  refine ⟨⟨regs, frame, ?_, r.root, ?_⟩, r.payload, ?_, ?_, ?_⟩
  · rw [init_memory r.regs]
    exact (((keep.items.table r.table).local_write g (by decide : 8 + 8 ≤ 56) _).local_write g
      (by decide : 16 + 8 ≤ 56) _).local_write g (by decide : 24 + 8 ≤ 56) _
  · have count := (scan_keeps (s := s) (m := t.mem) (v := t.regs.rax) 0 (by decide)).trans
      (keep.locals.word (j := 0) (by decide))
    simp only [BitVec.add_zero, localRead] at count
    rw [init_memory r.regs]; exact count.trans r.count
  · rw [init_memory r.regs]
    exact w.store (w.store (w.store (input.payload r.bytes) (by decide : 8 + 8 ≤ 56) _)
      (by decide : 16 + 8 ≤ 56) _) (by decide : 24 + 8 ≤ 56) _
  · rw [init_memory r.regs, scan_keeps 40 (by decide)]
    exact (keep.locals.word (j := 40) (by decide)).trans r.signature
  · rw [init_memory r.regs, outputRead, hseq.word (j := 72) (by decide)]
    have eq : mem.readSize .q (outputBase s + BitVec.ofNat 64 72) = t.regs.rax :=
      read_write_word _ _ _
    rw [eq]; exact r.value

end Discv5.ENRDecode.X86_64
