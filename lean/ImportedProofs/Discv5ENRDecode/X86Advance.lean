import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86NextRow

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

def advanceEvents (base : Val) (s : Cpu) (i : Nat) :=
  bumpEvents base (localBase s) ++ blockEvents base .at902
    {rax := BitVec.ofNat 64 (32 * (i+1)), r14 := rootAddress s}

theorem ScanState.advance (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (g : TableRights s a)
    (w : WireRights s a base layout off wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 886#64) (image : loaded (chunks layout) base t)
    (i : Nat) (pos : t.regs.get .r15 = BitVec.ofNat 64 i) (inside : i + 1 < rows.size)
    (room : pairCount s t.mem < 128) (prev : PreviousKey s t.mem off wire key) :
    ∃ seen u, Limited 32 (family base layout) a t seen u ∧ seen = advanceEvents base s i ∧
      ScanState s u a off wire rows ∧ u.rip = base + 295#64 ∧
      u.regs.get .r15 = BitVec.ofNat 64 (i+1 + (recordAt rows (i+1)).items) ∧
      PreviousKey s u.mem off wire key ∧ pairCount s u.mem = pairCount s t.mem + 1 ∧
      localRead s u.mem 24 = localRead s t.mem 24 ∧ Unchanged t.mem u.mem (outputBase s) 3208 := by
  obtain ⟨_, ⟨first, bound⟩, firstEq, state, next, index, offset, mem, out⟩ := r.bump_index h g w o pc image i pos
  obtain ⟨last, final, done, atRow⟩ := state.next_row g next
    (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code (i+1) inside index offset
  have previous : PreviousKey s (valueIndex t).mem off wire key := by
    rw [mem]
    exact ⟨(local_same (by decide) (by decide) (by decide)).trans prev.ptr, prev.nonzero,
      (local_same (by decide) (by decide) (by decide)).trans prev.width, prev.fit⟩
  have count : pairCount s (valueIndex t).mem = pairCount s t.mem + 1 := by
    unfold pairCount at *
    rw [mem, local_self, BitVec.toNat_add, show (1 : Val).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have mask : localRead s (valueIndex t).mem 24 = localRead s t.mem 24 := by
    rw [mem, local_same (by decide) (by decide) (by decide)]
  have lastEq : parentTrace Block.at902.ops (valueIndex t) = blockEvents base .at902
      {rax := BitVec.ofNat 64 (32 * (i+1)), r14 := rootAddress s} :=
    trace902 state.regs.live rfl next offset state.root
  exact ⟨_, _, ⟨first.append last, by count_steps⟩, by rw [firstEq, lastEq]; rfl, final, done, atRow, previous, count, mask, out⟩

def requiredCheck (t : Cpu) :=
  jumped (compared t (t.mem.readSize .q (t.regs.get .rsp + 24#64)) 3 6) .ne 229 6

theorem ScanState.required (r : ScanState s t a off wire rows)
    (g : TableRights s a) (pc : t.rip = base + 917#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    LinkedReplay (family base layout) a t (parentTrace Block.at917.ops t) (requiredCheck t) ∧
    ScanState s (requiredCheck t) a off wire rows ∧
    (requiredCheck t).rip = if localRead s t.mem 24 = 3 then base + 929#64 else base + 1158#64 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have read : DataPermitted a ⟨false, t.regs.get .rsp + 24#64, 8⟩ := by
    rw [sp]; exact g.load 24 (by decide)
  have first : Run a t [⟨.bin .cmp .q (.mem (baseAddress .rsp 24#64)) (.imm 3), 6⟩]
      (compared t (t.mem.readSize .q (t.regs.get .rsp + 24#64)) 3 6) := by
    refine ⟨⟨⟨[⟨false, t.regs.get .rsp + 24#64, 8⟩], ?_, by simpa using read⟩, trivial⟩, ?_, r.regs.live⟩
    · change some [(⟨false, (baseAddress .rsp 24#64).addr t (t.rip + 6#64), 8⟩ :
        Crypto.ARM64.Imported.DataAccess)] = _
      rw [address_at]
    · simp only [execute, List.foldl_cons, List.foldl_nil]
      rw [step_cmp_mem_imm _ _ _ r.regs.live rfl, address_at]; rfl
  have last := run_jcc a _ .ne 229 6 first.live (by
    simp only [compared, pc, BitVec.add_assoc]; exact (code.code 1158 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at917.ops (requiredCheck t) := first.append last
  refine ⟨run.replay (b := .at917) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_⟩
  simp only [requiredCheck, jumped, compared, cmp_ne, sp, localRead, pc, BitVec.add_assoc, ne_eq, ite_not]
  rfl

end Discv5.ENRDecode.X86_64
