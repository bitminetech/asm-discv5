import ImportedProofs.Discv5ENRDecode.X86RememberKey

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

def pairCount (s : Cpu) (m : Mem) := (localRead s m 16).toNat

def pairLimit (t : Cpu) :=
  let v := loadWord (storeKey t) .r10 .rsp 16 5
  jumped (compared v (v.regs.get .r10) 128 7) .ae 728 6

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {key : Record}

theorem run_cmp_imm (a : Authority) (t : Cpu) (reg : GPR) (value : Val) (n : Nat) (live : t.ms = none) :
    Run a t [⟨.bin .cmp .q (.reg reg) (.imm value), n⟩]
      (compared t (t.regs.get reg) value n) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_cmp_reg_imm _ _ _ live]
  simp [compared, Cpu.getReg, Value.trunc_q]

theorem ScanState.limit (r : ScanState s t a off wire rows) (args : KeyArguments s t off key)
    (pc : t.rip = base + 402#64)
    (g : TableRights s a) (h : CountRights base layout a s wire)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire)
    (image : loaded (chunks layout) base t) :
    LinkedReplay (family base layout) a t (parentTrace Block.at402.ops t) (pairLimit t) ∧
    ScanState s (pairLimit t) a off wire rows ∧
    (pairLimit t).regs.get .r10 = localRead s t.mem 16 ∧
    (pairLimit t).rip = if 128 ≤ pairCount s t.mem then base + 1158#64 else base + 430#64 := by
  obtain ⟨state, keep, _⟩ := r.remember args g h w o
  have start := (args.stored r.regs g).1
  have sp : (storeKey t).regs.get .rsp = localBase s := state.regs.stack
  have load := run_load a (storeKey t) .r10 .rsp 16 5 start.live (by
    rw [sp]; exact g.load 16 (by decide))
  let v := loadWord (storeKey t) .r10 .rsp 16 5
  have cmp := run_cmp_imm a v .r10 128 7 load.live
  have branch := run_jcc a _ .ae 728 6 cmp.live (by
    simp only [compared, v, loadWord, storeKey, storeWord, pc, BitVec.add_assoc]
    exact (h.code.code 1158 (by rw [size_eq]; decide)).1)
  have all : Run a t Block.at402.ops (pairLimit t) := ((start.append load).append cmp).append branch
  have count : v.regs.get .r10 = localRead s t.mem 16 := by
    change (storeKey t).mem.readSize .q ((storeKey t).regs.get .rsp + 16) = _
    rw [sp]; exact keep 16 (by decide)
  refine ⟨all.replay (b := .at402) pc image h.code, ⟨⟨⟨state.regs.live, state.regs.forward, state.regs.stack, state.regs.input, state.regs.scratch, state.regs.output⟩,
    ⟨state.frame.live, state.frame.stack, state.frame.link, state.frame.saved⟩, state.table, state.root, state.count⟩,
    state.payload, state.bytes, state.signature, state.seq⟩, count, ?_⟩
  change (jumped (compared v (v.regs.get .r10) 128 7) .ae 728 6).rip = _
  simp only [jumped, compared, cmp_ae, count, pairCount]
  simp only [v, loadWord, storeKey, storeWord, pc, BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.X86_64
