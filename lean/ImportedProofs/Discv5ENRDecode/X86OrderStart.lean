import ImportedProofs.Discv5ENRDecode.X86OrderLoop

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
open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)

def zeroIndex (t : Cpu) : Cpu :=
  {t with
    regs := t.regs.set .rcx 0
    flags := Flags.logic .d 0 (t.oracle.bits t.oracle.cursor) t.flags
    oracle := t.oracle.draw.2
    rip := t.rip + 2#64}

def orderStart (t : Cpu) := zeroIndex (loadWord t .r8 .rsp 32 5)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem row_bytes {r : Record} (fit : r.offset + r.length ≤ wire.size) :
    rowBytes wire r = (wireRowBytes wire r).data.toList := by
  have len : (wireRowBytes wire r).size = r.length := by
    rw [wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  apply List.ext_getElem
  · simp only [rowBytes, List.length_map, List.length_range, Array.length_toList]
    exact len.symm
  · intro i hi he
    have bound : i < (wireRowBytes wire r).size := by simpa only [Array.length_toList] using he
    have pos : r.offset + i < wire.size := by omega
    simp only [rowBytes, List.getElem_map, List.getElem_range, getElem!_pos wire.data (r.offset + i)
      (show r.offset + i < wire.data.size from pos)]
    change wire[r.offset + i] = (wireRowBytes wire r)[i]
    exact (ByteArray.getElem_extract bound).symm

theorem ScanState.order_start (r : ScanState s t a off wire rows)
    (g : TableRights s a) (pc : t.rip = base + 346#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    LinkedReplay (family base layout) a t (parentTrace Block.at346.ops t) (orderStart t) ∧
    ScanState s (orderStart t) a off wire rows ∧ (orderStart t).rip = base + 353#64 ∧
    (orderStart t).regs.get .r8 = localRead s t.mem 32 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have first := run_load a t .r8 .rsp 32 5 r.regs.live (by rw [sp]; exact g.load 32 (by decide))
  have zero (v : Cpu) (live : v.ms = none) :
      Run a v [⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩] (zeroIndex v) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_xor_reg_reg _ _ _ live]
    simp only [BitVec.xor_self, zeroIndex]
    rfl
  have run : Run a t Block.at346.ops (orderStart t) := first.append (zero _ first.live)
  refine ⟨run.replay (b := .at346) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_, ?_⟩
  · change t.rip + 5#64 + 2#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · change t.mem.readSize .q (t.regs.get .rsp + 32#64) = _
    rw [sp]; rfl

def keyAddress (s : Cpu) (off : Nat) (key : Record) :=
  dataBase s off + BitVec.ofNat 64 key.offset

structure KeyArguments (s t : Cpu) (off : Nat) (key : Record) : Prop where
  ptr : t.regs.get .rsi = keyAddress s off key
  width : t.regs.get .rdx = BitVec.ofNat 64 key.length

structure PreviousKey (s : Cpu) (m : Mem) (off : Nat) (wire : ByteArray) (key : Record) : Prop where
  ptr : localRead s m 8 = keyAddress s off key
  nonzero : keyAddress s off key ≠ 0
  width : localRead s m 32 = BitVec.ofNat 64 key.length
  fit : key.offset + key.length ≤ wire.size

end Discv5.ENRDecode.X86_64
