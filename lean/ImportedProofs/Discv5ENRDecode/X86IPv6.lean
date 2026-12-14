import ImportedProofs.Discv5ENRDecode.X86Slot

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

def ip6Data (t : Cpu) := ipLane (ipLane t 0 96 3) 8 104 4
def ip6Finish (t : Cpu) := jumpTo (markOptional (ip6Data t) 4) 114 2

def ip6Write (s : Cpu) (m : Mem) (off : Nat) (value : Record) :=
  outputWrite s (outputWrite s m 96 (m.readSize .q (keyAddress s off value))) 104
    (m.readSize .q (keyAddress s off value + 8))

theorem ScanState.ip6_finish (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 747#64) (image : loaded (chunks layout) base t)
    (args : Dispatch base s t off key value) (fit : value.offset + 16 ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at747.ops t) (ip6Finish t) ∧
    ScanState s (ip6Finish t) a off wire rows ∧ FieldFrame s off wire t.mem (ip6Finish t).mem ∧
    (ip6Finish t).rip = base + 886#64 ∧
    (ip6Finish t).mem = flagWrite s (ip6Write s t.mem off value) 4 := by
  obtain ⟨first, half, f, put⟩ := r.lane h o 0 96 3 (by decide) (by decide) args.payload (by omega)
  obtain ⟨second, ready, g, put'⟩ := half.lane h o 8 104 4 (by decide) (by decide)
    (value := value) args.payload (by omega)
  have same : (ipLane t 0 96 3).mem.readSize .q (keyAddress s off value + BitVec.ofNat 64 8) =
      t.mem.readSize .q (keyAddress s off value + BitVec.ofNat 64 8) := by
    rw [keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f.wireBytes.word (by omega)
  have data : (ip6Data t).mem = ip6Write s t.mem off value := by
    refine put'.trans ?_
    rw [same, put, BitVec.add_zero]
    rfl
  obtain ⟨third, state, k, mem⟩ := ready.optional h o 4
  have done : (ip6Finish t).rip = base + 886#64 := by
    simp only [ip6Finish, jumpTo, markOptional, setFlag, ip6Data, ipLane, slotStore, storeWord, loadWord, pc,
      BitVec.add_assoc]; rfl
  have jump := run_jump a _ 114 2 third.live (by
    change canonical (ip6Finish t).rip = true
    rw [done]; exact (h.code.code 886 (by rw [size_eq]; decide)).1)
  have both : Run a t Block.at747.ops (ip6Finish t) := first.append (second.append (third.append jump))
  refine ⟨both.replay (b := .at747) pc image h.code, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, (f.trans g).trans k, done, mem.trans ?_⟩
  exact congrArg (fun m => flagWrite s m 4) data

end Discv5.ENRDecode.X86_64
