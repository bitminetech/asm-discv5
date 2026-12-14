import ImportedProofs.Discv5ENRDecode.X86SetFlag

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
open Discv5.Bucket.X86_64 (read_write_word)

def markField (t : Cpu) (mask : Val) := setFlag t .rsp 24 mask 6

def markIdentity (t : Cpu) := jumpTo (markField t 1) 275 5

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem ScanState.mark (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire) (mask : Val) :
    Run a t [⟨.bin .or .q (.mem (baseAddress .rsp 24)) (.imm mask), 6⟩] (markField t mask) ∧
    ScanState s (markField t mask) a off wire rows ∧
    (markField t mask).mem = localWrite s t.mem 24 (localRead s t.mem 24 ||| mask) ∧
    localRead s (markField t mask).mem 24 = localRead s t.mem 24 ||| mask ∧
    Unchanged t.mem (markField t mask).mem (outputBase s) 3208 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have run := run_flag a t .rsp 24 mask 6 r.regs.live (by rw [sp]; exact g.load 24 (by decide))
    (by rw [sp]; exact g.write 24 (by decide))
  have mem : (markField t mask).mem = localWrite s t.mem 24 (localRead s t.mem 24 ||| mask) := by
    simp only [markField, setFlag, sp]; rfl
  have out : Unchanged t.mem (markField t mask).mem (outputBase s) 3208 := by
    rw [mem]; exact local_output o h.outputValid (by decide)
  have frame := r.frame.local_write (u := markField t mask) r.regs.live rfl (by decide : 24 + 8 ≤ 56) mem
  refine ⟨run, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    frame, ?_, r.root, ?_⟩, r.payload, ?_, ?_, ?_⟩, mem, ?_, out⟩
  · rw [mem]; exact r.table.local_write g (by decide) _
  · have count : localRead s (markField t mask).mem 0 = localRead s t.mem 0 := by
      rw [mem, local_same (by decide) (by decide) (by decide)]
    simp only [localRead, BitVec.add_zero] at count
    exact count.trans r.count
  · rw [mem]; exact w.store r.bytes (by decide) _
  · rw [mem, local_same (by decide) (by decide) (by decide)]; exact r.signature
  · rw [outputRead, out.word (j := 72) (by decide)]; exact r.seq
  · rw [mem, local_self]

theorem ScanState.identity_flag (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 600#64) (image : loaded (chunks layout) base t) :
    LinkedReplay (family base layout) a t (parentTrace Block.at600.ops t) (markIdentity t) ∧
    ScanState s (markIdentity t) a off wire rows ∧ (markIdentity t).rip = base + 886#64 ∧
    (markIdentity t).mem = localWrite s t.mem 24 (localRead s t.mem 24 ||| 1) := by
  obtain ⟨run, state, mem, _, _⟩ := r.mark h g w o 1
  have done : (markIdentity t).rip = base + 886#64 := by
    simp only [markIdentity, jumpTo, markField, setFlag, pc, BitVec.add_assoc]; rfl
  have jump := run_jump a _ 275 5 run.live (by
    change canonical (markIdentity t).rip = true
    rw [done]; exact (h.code.code 886 (by rw [size_eq]; decide)).1)
  have both : Run a t Block.at600.ops (markIdentity t) := run.append jump
  exact ⟨both.replay (b := .at600) pc image h.code, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, done, mem⟩

end Discv5.ENRDecode.X86_64
