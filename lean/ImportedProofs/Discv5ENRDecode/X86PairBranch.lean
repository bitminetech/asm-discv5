import ImportedProofs.Discv5ENRDecode.X86PairKind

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

def pairBranch (t : Cpu) := pairValue (pairKind (pairHead t))

def headFields (m : Mem) (dst : Val) (key value : Record) :=
  putField (keyFields m dst key) dst 16 (rowKind value)

structure ValueRegisters (s t : Cpu) (n : Nat) (value : Record) : Prop where
  slot : t.regs.get .r10 = pairPtr s n
  offset : t.regs.get .r8 = BitVec.ofNat 64 value.offset
  width : t.regs.get .r9 = BitVec.ofNat 64 value.length

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {i : Nat} {v : Cpu}

theorem ScanState.pair_branch (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (g : TableRights s a)
    (pc : t.rip = base + 455#64) (image : loaded (chunks layout) base t)
    (setup : PairSetup s v t off wire rows i) :
    let n := pairCount s v.mem
    let key := recordAt rows i
    let value := recordAt rows (i + 1)
    LinkedReplay (family base layout) a t (parentTrace Block.at455.ops t) (pairBranch t) ∧
    ScanState s (pairBranch t) a off wire rows ∧
    ValueRegisters s (pairBranch t) n value ∧ KeyArguments s (pairBranch t) off key ∧
    FieldFrame s off wire t.mem (pairBranch t).mem ∧
    (pairBranch t).mem = headFields t.mem (pairPtr s n) key value ∧
    (pairBranch t).rip = if value.kind = .bytes then base + 542#64 else base + 497#64 := by
  dsimp only
  obtain ⟨head, state, dest, key, keep⟩ := r.pair_head h o setup.room setup.key setup.stride
  obtain ⟨kind, state', tag, stored, frame⟩ :=
    state.pair_kind h o g setup.room dest setup.present setup.value
  have here : (pairKind (pairHead t)).rip = base + 483#64 := by
    simp only [pairKind, pairHead, storeField, loadWord, subReg, copyReg, pairDest, pc, BitVec.add_assoc]
    rfl
  obtain ⟨valRun, result, start, width, branch⟩ :=
    state'.pair_value g here (h.code.code 542 (by rw [size_eq]; decide)).1 setup.present setup.value tag
  have all : Run a t Block.at455.ops (pairBranch t) := (head.append kind).append valRun
  refine ⟨all.replay (b := .at455) pc image h.code, result, ⟨dest, start, width⟩,
    ⟨setup.key.ptr, setup.key.width⟩, keep.trans frame, ?_, branch⟩
  rw [key] at stored
  exact stored

end Discv5.ENRDecode.X86_64
