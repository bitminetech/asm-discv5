import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86TracePrefix
import ImportedProofs.Discv5ENRDecode.X86Stride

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

def keyKind (t : Cpu) := tested (addReg t .rcx .r14 3) .rcx 0 1 4 .ne 833

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem ScanState.kind (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 312#64) (g : TableRights s a) (i : Nat) (inside : i < rows.size)
    (index : t.regs.get .rcx = BitVec.ofNat 64 (32 * i))
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    LinkedReplay (family base layout) a t (parentTrace Block.at312.ops t) (keyKind t) ∧
    ScanState s (keyKind t) a off wire rows ∧ (keyKind t).regs.get .rcx = rowPtr s i ∧
    (keyKind t).rip = if (recordAt rows i).kind = .bytes then base + 325#64 else base + 1158#64 := by
  let c := addReg t .rcx .r14 3
  have ptr : c.regs.get .rcx = rowPtr s i := by
    change t.regs.get .rcx + t.regs.get .r14 = _
    rw [index, r.root, BitVec.add_comm, rootAddress, rowPtr, BitVec.ofNat_add, BitVec.add_assoc]
  have bound := r.table.bound
  have read : DataPermitted a ⟨false, c.regs.get .rcx + 0, 8⟩ := by
    simp only [ptr, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact g.read (24 + 32 * i) (by omega)
  have here : c.rip = base + 315#64 := by simp only [c, addReg, pc, BitVec.add_assoc]; rfl
  have first := run_add a t .rcx .r14 3 r.regs.live
  have test := run_test a c .rcx 0 1 4 .ne 833 first.live read (by
    simp only [here, BitVec.add_assoc]
    exact (code.code 1158 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at312.ops (keyKind t) := first.append test
  refine ⟨run.replay (b := .at312) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ptr, ?_⟩
  have kind := (r.table.row i inside).kind
  change (tested c .rcx 0 1 4 .ne 833).rip = _
  simp only [tested, compared, jumped, cmp_ne, ptr, here,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  change (if t.mem.readSize .q (rowPtr s i) ≠ 1 then
    base + 315#64 + 4#64 + 6#64 + 833 else base + 315#64 + 4#64 + 6#64) = _
  rw [kind]
  cases (recordAt rows i).kind <;> simp [BitVec.add_assoc]

def keyTestEvents (base stack root : Val) (i : Nat) :=
  (blockEvents base .at295 {rsp := stack} ++
    (blockEvents base .at305 {} ++ [(base + 308#64, Extra.stride.instr, [])])) ++
    blockEvents base .at312 {rcx := BitVec.ofNat 64 (32 * i), r14 := root}

def keyChecked (t : Cpu) := keyKind (keyStride (scanGuard t))

theorem ScanState.key (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 295#64) (g : TableRights s a)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (i : Nat) (index : (t.regs.get .r15).toNat = i) (inside : i < rows.size) :
    ∃ seen, Limited 12 (family base layout) a t seen (keyChecked t) ∧
    seen = keyTestEvents base (localBase s) (rootAddress s) i ∧ ScanState s (keyChecked t) a off wire rows ∧ (keyChecked t).regs.get .rcx = rowPtr s i ∧
    (keyChecked t).rip = if (recordAt rows i).kind = .bytes then base + 325#64 else base + 1158#64 := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  obtain ⟨first, state, here⟩ := r.guard g pc image code
  rw [index, if_neg (Nat.not_le.mpr inside)] at here
  obtain ⟨_, ⟨next, nextBound⟩, nextEq, state', here', addr⟩ := state.stride_key here (first.keeps_code keep image) code
  have atIndex : ((scanGuard t).regs.get .r15).toNat = i := index
  rw [atIndex] at addr
  obtain ⟨last, result⟩ := state'.kind here' g i inside addr
    ((first.append next).keeps_code keep image) code
  refine ⟨_, ⟨(first.append next).append last, by count_steps⟩, ?_, result⟩
  have head : parentTrace Block.at295.ops t = blockEvents base .at295 {rsp := localBase s} :=
    trace295 r.regs.live rfl pc r.regs.stack
  rw [head, nextEq, keyTestEvents]
  exact congrArg _ (trace312 state'.regs.live rfl here' addr state'.root)

end Discv5.ENRDecode.X86_64
