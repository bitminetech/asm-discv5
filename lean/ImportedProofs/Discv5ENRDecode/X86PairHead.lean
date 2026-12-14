import ImportedProofs.Discv5ENRDecode.X86FieldFrame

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
open Crypto.Poly1305.X86_64 (move)

def pairHeadOps : List Instr :=
  [⟨.lea .q .r10 pairAddr, 8⟩, move .rax .rsi,
    ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩,
    ⟨.mov .d (.mem (baseAddress .r10 0)) (.reg .rax), 3⟩,
    ⟨.mov .d (.mem (baseAddress .r10 4)) (.reg .rdx), 4⟩]

def pairHead (t : Cpu) :=
  let c := subReg (copyReg (pairDest t) .rax .rsi) .rax .r13
  storeField (storeField c .rax 0 3) .rdx 4 4

def keyFields (m : Mem) (ptr : Val) (key : Record) :=
  putField (putField m ptr 0 (BitVec.ofNat 64 key.offset)) ptr 4 (BitVec.ofNat 64 key.length)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {n : Nat} {key : Record}

theorem ScanState.pair_head (r : ScanState s t a off wire rows) (h : CountRights base layout a s wire)
    (o : OutputRights s a off wire) (room : n < 128) (args : KeyArguments s t off key)
    (scale : t.regs.get .r10 = BitVec.ofNat 64 (24 * n)) :
    Run a t pairHeadOps (pairHead t) ∧
    ScanState s (pairHead t) a off wire rows ∧
    (pairHead t).regs.get .r10 = pairPtr s n ∧
    (pairHead t).mem = keyFields t.mem (pairPtr s n) key ∧
    FieldFrame s off wire t.mem (pairHead t).mem := by
  let v := subReg (copyReg (pairDest t) .rax .rsi) .rax .r13
  have dest := output_slot r.regs scale
  have start := run_dest a t r.regs.live
  have ptr := run_copyReg a _ .rax .rsi start.live
  have sub := run_sub a _ .rax .r13 ptr.live
  have value : v.regs.get .rax = BitVec.ofNat 64 key.offset := by
    change t.regs.get .rsi - t.regs.get .r13 = _
    rw [args.ptr, keyAddress, r.payload, BitVec.add_comm, BitVec.add_sub_cancel]
  have offWrite := run_store_field a v .rax 0 3 sub.live
    (o.field room dest (j := 0) (by decide))
  have lenWrite := run_store_field a _ .rdx 4 4 offWrite.live
    (o.field room dest (j := 4) (by decide))
  have mem : (pairHead t).mem = keyFields t.mem (pairPtr s n) key := by
    change putField (putField t.mem ((pairDest t).regs.get .r10) 0 (v.regs.get .rax))
      ((pairDest t).regs.get .r10) 4 (t.regs.get .rdx) = _
    rw [dest, value, args.width]; rfl
  have frame : FieldFrame s off wire t.mem (pairHead t).mem := by
    rw [mem]
    exact (field_frame h o _ room (j := 0) (by decide) _).trans
      (field_frame h o _ room (j := 4) (by decide) _)
  exact ⟨(((start.append ptr).append sub).append offWrite).append lenWrite,
    frame.scan r ⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch,
      r.regs.output⟩ rfl rfl, dest, mem, frame⟩

end Discv5.ENRDecode.X86_64
