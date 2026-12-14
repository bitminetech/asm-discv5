import ImportedProofs.Discv5ENRDecode.X86KeyGate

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

open Rlp.Reference (Record)

def rememberKey (s : Cpu) (m : Mem) (off : Nat) (key : Record) :=
  localWrite s (localWrite s m 8 (keyAddress s off key)) 32 (BitVec.ofNat 64 key.length)

def storeKey (t : Cpu) := storeWord (storeWord t .rsp 8 .rsi 5) .rsp 32 .rdx 5

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {key : Record}

theorem KeyArguments.stored (r : ParseRegisters s t) (args : KeyArguments s t off key)
    (g : TableRights s a) :
    Run a t [⟨.mov .q (.mem (baseAddress .rsp 8)) (.reg .rsi), 5⟩,
      ⟨.mov .q (.mem (baseAddress .rsp 32)) (.reg .rdx), 5⟩] (storeKey t) ∧
    (storeKey t).mem = rememberKey s t.mem off key := by
  have sp : t.regs.get .rsp = localBase s := r.stack
  have first := run_store a t .rsp 8 .rsi 5 r.live (by rw [sp]; exact g.write 8 (by decide))
  have next := run_store a _ .rsp 32 .rdx 5 first.live (by
    change DataPermitted a ⟨true, t.regs.get .rsp + 32, 8⟩
    rw [sp]; exact g.write 32 (by decide))
  refine ⟨first.append next, ?_⟩
  simp only [storeKey, storeWord, args.ptr, args.width, sp, rememberKey, localWrite]
  rfl

theorem ScanState.remember (r : ScanState s t a off wire rows) (args : KeyArguments s t off key)
    (g : TableRights s a) (h : CountRights base layout a s wire)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire) :
    ScanState s (storeKey t) a off wire rows ∧
      (∀ j, (j = 16 ∨ j = 24) → localRead s (storeKey t).mem j = localRead s t.mem j) ∧
      Unchanged t.mem (storeKey t).mem (outputBase s) 3208 := by
  have mem := (args.stored r.regs g).2
  let v := storeWord t .rsp 8 .rsi 5
  have saved : v.mem = localWrite s t.mem 8 (keyAddress s off key) := by
    change t.mem.writeSize .q (t.regs.get .rsp + 8) (t.regs.get .rsi) = _
    rw [args.ptr, r.regs.stack]; rfl
  have first := r.frame.local_write (u := v) r.regs.live rfl (by decide : 8 + 8 ≤ 56) saved
  have frame : Frame s (storeKey t) :=
    first.local_write r.regs.live rfl (slot := 32) (value := BitVec.ofNat 64 key.length)
      (by decide) (by rw [mem, saved]; rfl)
  have untouched (j : Nat) (fit : j = 0 ∨ j = 16 ∨ j = 24 ∨ j = 40) :
      localRead s (storeKey t).mem j = localRead s t.mem j := by
    rw [mem, rememberKey, local_same (by decide) (by omega) (by omega),
      local_same (by decide) (by omega) (by omega)]
  have out : Unchanged t.mem (storeKey t).mem (outputBase s) 3208 := by
    rw [mem]
    exact (local_output o h.outputValid (by decide : 8 + 8 ≤ 56)).trans
      (local_output o h.outputValid (by decide : 32 + 8 ≤ 56))
  refine ⟨⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    frame, ?_, r.root, ?_⟩, r.payload, ?_, (untouched 40 (by decide)).trans r.signature, ?_⟩,
    fun j hj => untouched j (by omega), out⟩
  · rw [mem]
    exact (r.table.local_write g (by decide : 8 + 8 ≤ 56) _).local_write g (by decide : 32 + 8 ≤ 56) _
  · have count := untouched 0 (by decide)
    simp only [localRead, BitVec.add_zero] at count
    exact count.trans r.count
  · rw [mem]
    exact w.store (w.store r.bytes (by decide : 8 + 8 ≤ 56) _) (by decide : 32 + 8 ≤ 56) _
  · rw [outputRead, out.word (j := 72) (by decide)]; exact r.seq

theorem KeyArguments.previous (r : ParseRegisters s t) (args : KeyArguments s t off key)
    (g : TableRights s a) (nonzero : keyAddress s off key ≠ 0)
    (bound : key.offset + key.length ≤ wire.size) :
    PreviousKey s (storeKey t).mem off wire key := by
  rw [(args.stored r g).2, rememberKey]
  exact ⟨(local_same (by decide) (by decide) (by decide)).trans local_self, nonzero, local_self, bound⟩

end Discv5.ENRDecode.X86_64
