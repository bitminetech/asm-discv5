import ImportedProofs.Discv5ENRDecode.X86PairLimit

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

def valueGuard (t : Cpu) :=
  let v := moveAddress t .rcx .r15 1 4
  jumped (compared v (v.regs.get .rcx) (v.mem.readSize .q (v.regs.get .rsp)) 4) .ae 714 6

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem ScanState.value_guard (r : ScanState s t a off wire rows) (g : TableRights s a)
    (pc : t.rip = base + 430#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (i : Nat) (index : (t.regs.get .r15).toNat = i)
    (inside : i < rows.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at430.ops t) (valueGuard t) ∧
    ScanState s (valueGuard t) a off wire rows ∧
    (valueGuard t).regs.get .rcx = BitVec.ofNat 64 (i + 1) ∧
    (valueGuard t).rip = if rows.size ≤ i + 1 then base + 1158#64 else base + 444#64 := by
  let v := moveAddress t .rcx .r15 1 4
  have sp : v.regs.get .rsp = localBase s := r.regs.stack
  have ptr : v.regs.get .rcx = BitVec.ofNat 64 (i + 1) := by
    change t.regs.get .r15 + 1 = _
    rw [← index, BitVec.ofNat_add, BitVec.ofNat_toNat]; rfl
  have here : v.rip = base + 434#64 := by
    change t.rip + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have start := run_lea a t .rcx .r15 1 4 r.regs.live
  have test := run_cmp_load a v .rcx .rsp 4 start.live (by rw [sp]; simpa using g.load 0 (by decide))
  have branch := run_jcc a _ .ae 714 6 test.live (by
    simp only [compared, here, BitVec.add_assoc]
    exact (code.code 1158 (by rw [size_eq]; decide)).1)
  have all : Run a t Block.at430.ops (valueGuard t) := (start.append test).append branch
  refine ⟨all.replay (b := .at430) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ptr, ?_⟩
  have bound := r.table.bound
  change (jumped (compared v (v.regs.get .rcx) (v.mem.readSize .q (v.regs.get .rsp)) 4) .ae 714 6).rip = _
  have mem : v.mem = t.mem := rfl
  simp only [jumped, compared, cmp_ae, ptr, sp, mem, r.count, here, BitVec.add_assoc, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : rows.size < 2^64), Nat.mod_eq_of_lt (by omega : i + 1 < 2^64)]
  rfl

end Discv5.ENRDecode.X86_64
