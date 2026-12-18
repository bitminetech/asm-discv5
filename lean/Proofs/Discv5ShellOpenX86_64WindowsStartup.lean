import Proofs.Discv5ShellOpenX86_64WindowsReport

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellClose.Windows (ResourceState cleanupOutcome)
open Discv5.ShellClose.Linux (Socket)
open Discv5.ShellReceive.X86_64.Linux (lea load store)
variable {owner : Nat} {r : ResourceState} {old : Option UInt32}

set_option maxRecDepth 5000

def nativeMemory (s : Cpu) (flags : Clobbers) (op : Operation) (m : Mem)
    (patch : List (Address × UInt8)) : Mem :=
  (flags op).writeHome (s.regs.rsp - 656) (applyWrites m patch)

def StartupBytes (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  ∀ version, c.replies.startup = .ok version → ∀ m : Mem,
    (nativeMemory s flags .startup m (edits (scratch s).data c.startup)).readSize .w
      (scratch s).data = version.zeroExtend 64

theorem Site.memory (site : Site) (p : Path ep s c flags t v site.index n log old)
    (e : Entry g ep s) (args : arguments (site.entered s t) site.op =
      request (scratch s) ep (allocated c.replies) site.op) :
    (site.finish s t c flags old).mem =
      nativeMemory s flags site.op (site.entered s t).mem
        (writes c (request (scratch s) ep (allocated c.replies) site.op)) := by
  have stack : (site.entered s t).regs.rsp = s.regs.rsp - 656 := (site.called p e).stack
  change (flags site.op).writeHome (site.entered s t).regs.rsp
    (applyWrites (site.entered s t).mem (writes c (arguments (site.entered s t) site.op))) = _
  rw [args, stack]
  rfl

theorem startupCall (e : Entry g ep s) (c : Exchange) (flags : Clobbers) :
    ∃ u, Path ep s c flags u (initialized ep) 31 23 [entryReceipt s ep c .startup] ∧
      u.regs.rax.truncate 32 = (returned c.replies none .startup).truncate 32 ∧
      (∀ version, c.replies.startup = .ok version → StartupBytes s c flags →
        u.mem.readSize .w (scratch s).data = version.zeroExtend 64) := by
  obtain ⟨t, p⟩ := validate e c flags
  have version := p.move e 29 (.mov .d (.reg .rcx) (.imm 514)) 5 .rcx 514 rfl
    (moveImmediate _ p.work.live _ _ _ rfl)
  let a := moved t .rcx 514 5
  let b := moved a .rdx (t.regs.rsp + 184) 8
  have data : Path ep s c flags b (initialized ep) 30 20 [] :=
    version.move e 30 (lea .rdx .rsp 184) 8 .rdx (t.regs.rsp + 184) rfl
      (moveAddress _ version.work.live _ _ _ _)
  have args : arguments (Site.startup.entered s b) .startup =
      request (scratch s) ep (allocated c.replies) .startup := by
    change Call.startup 514 (t.regs.rsp + 184) = _
    rw [p.work.stack]; rfl
  refine ⟨_, Path.issue .startup data e args, Site.low .startup, ?_⟩
  intro ver ok bytes
  rw [Site.memory .startup data e args]
  exact bytes ver ok _

theorem startupFailure (e : Entry g ep s) (env : Ready .windows ep owner r c.replies)
    (flags : Clobbers) {err : UInt32} (reply : c.replies.startup = .error err) :
    Complete ep s c flags (failure (errorWord err)).output [entryReceipt s ep c .startup] := by
  obtain ⟨t, run, value, _⟩ := startupCall e c flags
  have valid := env.startup rfl
  rw [reply] at valid
  have nz : err.toBitVec ≠ 0 := by
    intro zero
    have pos : 0 < err.toBitVec.toNat := valid.1
    rw [zero] at pos
    contradiction
  rw [returned, reply] at value
  change t.regs.rax.truncate 32 = (errorWord err).truncate 32 at value
  rw [error_low] at value
  have test := run.test e 32
  have fail := test.branch e 33 .e 8 2 false rfl
    (by rw [Cc.eval, test_low, value, beq_eq_false_iff_ne.mpr nz])
    (by change (if failed c.replies.startup then 33 else 35 : Nat) = 33; rw [reply]; rfl)
  have save := fail.keepError e 34 err value
  have done := save.jump e 106 332 5
  exact report e done _ (show (moved _ .r14 (errorWord err) 3).regs.r14 = errorWord err from rfl)
    (by decide) (by funext cell; cases cell <;> rfl)

theorem startupOK (e : Entry g ep s) (bytes : StartupBytes s c flags) {version : BitVec 16}
    (reply : c.replies.startup = .ok version) :
    ∃ u, Path ep s c flags u (started ep) 37 27 [entryReceipt s ep c .startup] ∧
      u.mem.readSize .w (scratch s).data = version.zeroExtend 64 ∧ u.regs.r14 = 10092 := by
  obtain ⟨t, p, value, data⟩ := startupCall e c flags
  rw [returned, reply] at value
  have check := p.test e 32
  have pass := check.branch e 35 .e 8 2 true rfl
    (by rw [Cc.eval, test_low, value]; rfl)
    (by change (if failed c.replies.startup then 33 else 35 : Nat) = 35; rw [reply]; rfl)
  have live := pass.storeCell e 36 .life .rbp 16 (.imm 1) 8 1 rfl rfl rfl rfl
    (congrArg (· + _) pass.work.ctx) rfl rfl rfl rfl rfl rfl
  have next := live.move e 37 (.mov .d (.reg .r14) (.imm 10092)) 6 .r14 10092 rfl
    (moveImmediate _ live.work.live _ _ _ rfl)
  refine ⟨_, next, ?_, rfl⟩
  change (t.mem.writeSize .q (Cell.life.addr s) 1).readSize .w (scratch s).data = _
  rw [← data version reply bytes]
  have apart (j : Nat) (hj : j < 2) :
      (t.mem.writeSize .q (Cell.life.addr s) 1).read ((scratch s).data + BitVec.ofNat 64 j) =
        t.mem.read ((scratch s).data + BitVec.ofNat 64 j) := by
    apply Discv5.Bucket.X86_64.writeN_outside
    intro i fit eq
    have inside : (context s).Contains (Cell.life.addr s + BitVec.ofNat 64 i) := Cell.within e .life fit
    exact e.frameApart _ (workInFrame (workspace e (off := 184) (width := 2) (by decide) j hj)) (eq.symm ▸ inside)
  change (_ : Mem).readN _ 2 = t.mem.readN _ 2
  have lo := apart 0 (by decide)
  have hi := apart 1 (by decide)
  rw [BitVec.add_zero] at lo
  simp only [Mem.readN]
  rw [lo]
  rw [show 1#64 = (1 : Val) from rfl] at hi
  rw [hi]

end Discv5.ShellOpen.X86_64.Windows
