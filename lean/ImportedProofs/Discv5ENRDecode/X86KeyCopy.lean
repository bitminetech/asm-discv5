import ImportedProofs.Discv5ENRDecode.X86LinkFrame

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64
open Discv5.Bucket.X86_64 (offset_in)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {e : Edge} {src dst : Val} {n : Nat}

def keySetup (t : Cpu) : Cpu :=
  let u := copyReg (moveAddress t .rdi .r12 32 5) .rsi .r8
  {u with regs := u.regs.set .rdx 33, rip := u.rip + 5#64}

theorem ScanState.key_setup (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 862#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a)
    {key value : Record} (args : Dispatch base s t off key value) :
    LinkedReplay (family base layout) a t (parentTrace Block.at862.ops t) (keySetup t) ∧
    ScanState s (keySetup t) a off wire rows ∧ (keySetup t).rip = base + 875#64 ∧
    (keySetup t).regs.get .rdi = compressedPtr s ∧
    (keySetup t).regs.get .rsi = keyAddress s off value ∧
    ((keySetup t).regs.get .rdx).toNat = 33 := by
  have first := run_lea a t .rdi .r12 32 5 r.regs.live
  have mid := run_copyReg a _ .rsi .r8 first.live
  let c := copyReg (moveAddress t .rdi .r12 32 5) .rsi .r8
  have last : Run a c [⟨.mov .d (.reg .rdx) (.imm 33), 5⟩] (keySetup t) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, mid.live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_reg_imm _ _ _ (show c.ms = none from mid.live)]
    rfl
  have run : Run a t Block.at862.ops (keySetup t) := first.append (mid.append last)
  refine ⟨run.replay (b := .at862) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_, ?_, args.payload, rfl⟩
  · simp only [keySetup, copyReg, moveAddress, pc, BitVec.add_assoc]; rfl
  · change t.regs.get .r12 + 32 = _
    rw [r.regs.output]; rfl

theorem read_copy_bytes {m : Mem} {xs : List UInt8} {ptr : Val}
    (bytes : ∀ i, ∀ hi : i < xs.length, m.read (ptr + BitVec.ofNat 64 i) = xs[i].toBitVec) :
    readBytes m ptr xs.length = xs.map UInt8.toBitVec := by
  induction xs generalizing ptr with
  | nil => rfl
  | cons x xs ih =>
    have head := bytes 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at head
    rw [List.length_cons, readBytes, head, List.map_cons]
    congr 1
    apply ih
    intro i hi
    have next := bytes (i+1) (by simpa)
    rw [List.getElem_cons_succ] at next
    rw [BitVec.add_assoc, BitVec.add_comm (1 : Val)]
    rw [BitVec.ofNat_add] at next
    exact next

theorem Payload.copy_bytes {m : Mem} {ptr : Val} (p : Payload a m ptr wire)
    {value : Record} (fit : value.offset + value.length ≤ wire.size) :
    readBytes m (ptr + BitVec.ofNat 64 value.offset) value.length = (rowBytes wire value).map UInt8.toBitVec := by
  have len : (rowBytes wire value).length = value.length := by simp [rowBytes]
  rw [← len]
  apply read_copy_bytes
  intro i hi
  have inside : value.offset + i < wire.size := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, p.bytes _ inside]
  simp only [rowBytes, List.getElem_map, List.getElem_range, getElem!_pos wire.data (value.offset + i) (show
      value.offset + i < wire.data.size from inside)]
  rfl

end Discv5.ENRDecode.X86_64
