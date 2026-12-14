import ImportedProofs.Discv5ENRDecode.X86IPv6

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

def udpFinish (t : Cpu) := jumpTo (markOptional (slotStore t 88 .rax) 2) 159 5

theorem ScanState.udp_finish (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 711#64) (image : loaded (chunks layout) base t) :
    LinkedReplay (family base layout) a t (parentTrace Block.at711.ops t) (udpFinish t) ∧
    ScanState s (udpFinish t) a off wire rows ∧ FieldFrame s off wire t.mem (udpFinish t).mem ∧
    (udpFinish t).rip = base + 886#64 ∧
    (udpFinish t).mem = flagWrite s (outputWrite s t.mem 88 (t.regs.get .rax)) 2 := by
  obtain ⟨first, ready, f, put⟩ := r.slot h o 88 .rax (by decide) (by decide)
  obtain ⟨second, state, g, mem⟩ := ready.optional h o 2
  have done : (udpFinish t).rip = base + 886#64 := by
    simp only [udpFinish, jumpTo, markOptional, setFlag, slotStore, storeWord, pc, BitVec.add_assoc]; rfl
  have jump := run_jump a _ 159 5 second.live (by
    change canonical (udpFinish t).rip = true
    rw [done]; exact (h.code.code 886 (by rw [size_eq]; decide)).1)
  have both : Run a t Block.at711.ops (udpFinish t) := first.append (second.append jump)
  rw [put] at mem
  exact ⟨both.replay (b := .at711) pc image h.code, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, f.trans g, done, mem⟩

def udp6Finish (t : Cpu) := jumpTo (markOptional (slotStore t 112 .rax) 8) 59 2

theorem ScanState.udp6_finish (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 814#64) (image : loaded (chunks layout) base t) :
    LinkedReplay (family base layout) a t (parentTrace Block.at814.ops t) (udp6Finish t) ∧
    ScanState s (udp6Finish t) a off wire rows ∧ FieldFrame s off wire t.mem (udp6Finish t).mem ∧
    (udp6Finish t).rip = base + 886#64 ∧
    (udp6Finish t).mem = flagWrite s (outputWrite s t.mem 112 (t.regs.get .rax)) 8 := by
  obtain ⟨first, ready, f, put⟩ := r.slot h o 112 .rax (by decide) (by decide)
  obtain ⟨second, state, g, mem⟩ := ready.optional h o 8
  have done : (udp6Finish t).rip = base + 886#64 := by
    simp only [udp6Finish, jumpTo, markOptional, setFlag, slotStore, storeWord, pc, BitVec.add_assoc]; rfl
  have jump := run_jump a _ 59 2 second.live (by
    change canonical (udp6Finish t).rip = true
    rw [done]; exact (h.code.code 886 (by rw [size_eq]; decide)).1)
  have both : Run a t Block.at814.ops (udp6Finish t) := first.append (second.append jump)
  rw [put] at mem
  exact ⟨both.replay (b := .at814) pc image h.code, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, f.trans g, done, mem⟩

end Discv5.ENRDecode.X86_64
