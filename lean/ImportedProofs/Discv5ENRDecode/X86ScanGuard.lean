import ImportedProofs.Discv5ENRDecode.X86ScanStart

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

def scanGuard (t : Cpu) :=
  jumped (compared t (t.regs.get .r15) (t.mem.readSize .q (t.regs.get .rsp)) 4) .ae 612 6

theorem run_cmp_load (a : Authority) (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get src, 8⟩) :
    Run a s [⟨.bin .cmp .q (.reg dst) (.mem {base := some src}), n⟩]
      (compared s (s.regs.get dst) (s.mem.readSize .q (s.regs.get src)) n) := by
  refine ⟨⟨⟨[⟨false, s.regs.get src, 8⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, ({base := some src} : Ea).addr s (s.rip + BitVec.ofNat 64 n), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    simp [Ea.addr, Ea.offset]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    simp [compared, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.readMem, Cpu.setRip, Cpu.getReg, Cpu.setFlags,
      Ea.addr, Ea.offset, Value.trunc_q]

theorem cmp_ae (x y : Val) (flags : Flags) :
    Cc.ae.eval (Flags.sub .q x y flags) = true ↔ y.toNat ≤ x.toNat := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc_q]

theorem ScanState.guard (r : ScanState s t a off wire rows)
    (g : TableRights s a) (pc : t.rip = base + 295#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    LinkedReplay (family base layout) a t (parentTrace Block.at295.ops t) (scanGuard t) ∧
    ScanState s (scanGuard t) a off wire rows ∧
    (scanGuard t).rip = if rows.size ≤ (t.regs.get .r15).toNat then base + 917#64 else base + 305#64 := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have read : DataPermitted a ⟨false, t.regs.get .rsp, 8⟩ := by
    rw [sp]; simpa using g.load 0 (by decide)
  have cmp := run_cmp_load a t .r15 .rsp 4 r.regs.live read
  have branch := run_jcc a _ .ae 612 6 cmp.live (by
    simp only [compared, pc, BitVec.add_assoc]
    exact (code.code 917 (by rw [size_eq]; decide)).1)
  have step : Run a t Block.at295.ops (scanGuard t) := cmp.append branch
  refine ⟨step.replay (b := .at295) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack,
    r.regs.input, r.regs.scratch, r.regs.output⟩, ⟨r.frame.live, r.frame.stack, r.frame.link,
    r.frame.saved⟩, r.table, r.root, r.count⟩, r.payload, r.bytes, r.signature, r.seq⟩, ?_⟩
  have bound := r.table.bound
  simp only [scanGuard, jumped, compared, cmp_ae, sp, pc, r.count, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : rows.size < 2^64), BitVec.add_assoc]
  rfl

end Discv5.ENRDecode.X86_64
