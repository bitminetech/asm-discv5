import ImportedProofs.Discv5ENRDecode.X86Bump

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

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

open Rlp.Reference (recordAt)

def valueRow (t : Cpu) := addReg t .rax .r14 3
def nextRow (t : Cpu) := jumpTo (copyReg (skipChildren (valueRow t)) .r15 .rcx) 0xfffffffffffffd92#64 5

theorem ScanState.next_row (r : ScanState s t a off wire rows)
    (g : TableRights s a) (pc : t.rip = base + 902#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (i : Nat) (inside : i < rows.size)
    (index : t.regs.get .rcx = BitVec.ofNat 64 i) (offset : t.regs.get .rax = BitVec.ofNat 64 (32 * i)) :
    LinkedReplay (family base layout) a t (parentTrace Block.at902.ops t) (nextRow t) ∧
    ScanState s (nextRow t) a off wire rows ∧ (nextRow t).rip = base + 295#64 ∧
    (nextRow t).regs.get .r15 = BitVec.ofNat 64 (i + (recordAt rows i).items) := by
  have first := run_add a t .rax .r14 3 r.regs.live
  have dest : (valueRow t).regs.get .rax = rowPtr s i := by
    change t.regs.get .rax + t.regs.get .r14 = _
    rw [offset, r.root, BitVec.add_comm, rootAddress, rowPtr, BitVec.ofNat_add, BitVec.add_assoc]
  have read : DataPermitted a ⟨false, (valueRow t).regs.get .rax + 24#64, 8⟩ := by
    rw [dest, rowPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have size := r.table.bound
    exact g.read _ (by omega)
  have second := run_skip a _ first.live read
  have third := run_copyReg a _ .r15 .rcx second.live
  have done : (nextRow t).rip = base + 295#64 := by
    simp only [nextRow, jumpTo, copyReg, skipChildren, valueRow, addReg, pc, BitVec.add_assoc]; rfl
  have jump := run_jump a _ 0xfffffffffffffd92#64 5 third.live (by
    change canonical (nextRow t).rip = true
    rw [done]; exact (code.code 295 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at902.ops (nextRow t) := first.append (second.append (third.append jump))
  refine ⟨run.replay (b := .at902) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, done, ?_⟩
  change t.regs.get .rcx + t.mem.readSize .q ((valueRow t).regs.get .rax + 24#64) = _
  rw [index, dest, (r.table.row i inside).items, BitVec.ofNat_add]

end Discv5.ENRDecode.X86_64
