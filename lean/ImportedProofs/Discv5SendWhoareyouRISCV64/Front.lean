import ImportedProofs.Discv5SendWhoareyouRISCV64.NativeEntry

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

abbrev Program.Peer (g : Program) := Option (PeerWrite g.layout g.place.ordinary)

structure Schedule (g : Program) where
  localSteps : Fragment → Nat → g.Peer
  jumps : Callee → g.Peer
  copies : CopySegment → Nat → g.Peer
  mask : Nat → g.Peer
  queue : Nat → g.Peer

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

def Schedule.localList (plan : Schedule g) (frag : Fragment) :=
  (List.range frag.count).map (plan.localSteps frag)

def Schedule.copyList (plan : Schedule g) (seg : CopySegment) :=
  (List.range (7 * seg.bytes + 2)).map (plan.copies seg)

def Schedule.tail (plan : Schedule g) : TailPeers g.layout g.place.ordinary :=
  ⟨plan.jumps .sendPacket, plan.queue, plan.localList .leave,
    by simp [Schedule.localList, Fragment.count]⟩

def serial (g : Program) : Schedule g :=
  ⟨fun _ _ => none, fun _ => none, fun _ _ => none, fun _ => none, fun _ => none⟩

theorem event_count (f : Fragment) (s : CPU) : (f.events s).length = f.count := by
  unfold Fragment.events
  cases f <;> rfl

theorem Schedule.localTicks (plan : Schedule g) (f : Fragment) (s : CPU) :
    (plan.localList f).length = (f.events s).length := by simp [Schedule.localList, event_count]

theorem Schedule.copyTicks (plan : Schedule g) (seg : CopySegment) :
    (plan.copyList seg).length = 7 * seg.bytes + 2 := by simp [Schedule.copyList]

def LocalSteps (plan : Schedule g) (s : CPU) (f : Fragment) (m n : RegisterMachine)
    (trace : List (List Access)) : Prop :=
  ∃ ops, ObservedPath g.layout g.place.ordinary s m (plan.localList f) ops n trace

def Branch (plan : Schedule g) (s : CPU) (call : Callee) (m n : RegisterMachine) : Prop :=
  ∃ ast, ObservedJump g.layout g.place.ordinary s g.base call m (plan.jumps call) ast n

def CopyPath (plan : Schedule g) (s : CPU) (seg : CopySegment) (m n : RegisterMachine)
    (trace : List Discv5.Copy.RISCV64.Access) : Prop :=
  ScheduledCopyPath g.layout g.place.ordinary (seg.callee.target g.binary g.base) m
    (plan.copyList seg) trace n ∧
  ∃ p : Discv5.Copy.RISCV64.Placement, ∃ out,
    Discv5.Copy.RISCV64.Entry p (seg.callee.target g.binary g.base) m ∧
    (∀ a, p.physical a = g.layout.backing a) ∧
    Discv5.Copy.RISCV64.input m = seg.source s ∧
    Discv5.Copy.RISCV64.output m = seg.target s ∧
    Discv5.Copy.RISCV64.Call (seg.callee.target g.binary g.base) m out trace ∧
    n = applyHistory (plan.copyList seg).reverse out

theorem copy_path {plan : Schedule g} {seg : CopySegment} {u : CPU} {trace}
    (run : CopyRun g.binary g.base seg s t m n u (plan.copyList seg) trace) :
    CopyPath plan s seg m n trace := by
  exact ⟨run.path, run.call⟩

structure FrontTrace where
  setup : List (List Access)
  header : List Discv5.Copy.RISCV64.Access
  arguments : List (List Access)
  mask : List (List Access)

def FrontPath (plan : Schedule g) (s : CPU) (m n : RegisterMachine) (trace : FrontTrace) : Prop :=
  ∃ a b c d e ops,
    LocalSteps plan s .header m a trace.setup ∧ Branch plan s .copyHeader a b ∧
    CopyPath plan s .header b c trace.header ∧
    LocalSteps plan s .mask c d trace.arguments ∧ Branch plan s .ctr d e ∧
    ObservedPath g.layout g.place.ordinary s e ((List.range trace.mask.length).map plan.mask)
      ops n trace.mask

def maskCPU (g : Program) (header : CPU) : CPU :=
  Callee.ctr.enter g.binary g.base (Fragment.mask.run header)

def copyEvents (g : Program) (seg : CopySegment) (s : CPU) :=
  Discv5.Copy.RISCV64.publicTrace (seg.callee.target g.binary g.base)
    seg.bytes (seg.target s).base (seg.source s).base

structure HeaderSite (g : Program) (s header : CPU) (challenge : Challenge) : Prop where
  pc : header.pc = Callee.copyHeader.resume g.base
  sp : header.reg 2#5 = s.reg 2#5 - 112#64
  ctx : header.reg 26#5 = s.reg 10#5
  prepared : HeaderReady s header challenge
  loan : MaskNativeLoan (Callee.ctr.target g.binary g.base) (maskCPU g header) g.layout.observed

def FrontShape (g : Program) (s : CPU) (challenge : Challenge) (tr : FrontTrace) : Prop :=
  ∃ header, HeaderSite g s header challenge ∧ tr.setup = Fragment.header.events s ∧
    tr.header = copyEvents g .header s ∧ tr.arguments = Fragment.mask.events header ∧
    tr.mask = wrapperSuccessEvents (maskCPU g header)

structure Masked (g : Program) (s t : CPU) (m n : RegisterMachine) (challenge : Challenge) : Prop where
  view : VirtualState g.layout n t
  system : SystemRegistersAgree m n
  frame : RAMFrame g.place.ordinary m n
  rights : SamePermission s t
  carried : Carried s t g.layout
  pc : t.pc = Callee.ctr.resume g.base
  record : t.reg 9#5 = s.reg 11#5
  output : t.reg 19#5 = (maskListRegion s).base
  ctx : t.reg 26#5 = s.reg 10#5
  fixed : ∀ r : Reg, r = 3 ∨ r = 4 → t.reg r = s.reg r
  payload : ∀ i : Nat, ∀ hi : i < challenge.maskedHeader.size,
    g.layout.observed (atByte ((CopySegment.masked.source s).base) i) →
    t.mem.read8 (atByte ((CopySegment.masked.source s).base) i) = challenge.maskedHeader[i].toBitVec

theorem front_run (entry : NativeEntry g s m actual challenge) (plan : Schedule g) :
    ∃ n t tr, FrontPath plan s m n tr ∧ FrontShape g s challenge tr ∧ Masked g s t m n challenge := by
  have q := entry.space
  have copy := entry.copyCode .copyHeader rfl
  have frame := callerFrame_inside q.validStack
  have align : (s.reg 2#5 - 112#64).toNat % 16 = 0 := by
    have lower := q.lower
    have aligned := q.align
    rw [BitVec.toNat_sub, show (112#64).toNat = 112 from rfl]
    omega
  obtain ⟨a, ops, b, ast, c, h, events, setup, jump, run, ready, sys, ram, rights⟩ :=
    linked_header_prefix entry.platform entry.initial entry.caller entry.pc
      (write_range q.ctx entry.access.scratchWrite (by change 11168 ≤ 65536; decide))
      (write_range frame.1 (fun a hit => entry.access.stackWrite a (frame.2 _ hit)) (Nat.le_refl _))
      align q.ctxAlign entry.record q.ctx q.validStack entry.access.recordCtx
      (fun a rec stk => q.stackRecord a stk rec) q.seeRecord q.seeCtx entry.textCtx entry.textStack
      (entry.copies .header) (fun i => ⟨(copy i).1, (copy i).2.2.2⟩)
      (fun i => (copy i).2.1) (fun i => (copy i).2.2.1)
      (entry.copyRAM .header (Fragment.header.run s))
      (plan.localList .header) (plan.localTicks _ _) (plan.jumps .copyHeader)
      (plan.copyList .header) (plan.copyTicks .header)
  obtain ⟨pre, eager, ctx⟩ := carry_header q.ctx run
  have loan := mask_loan q entry.access entry.mask entry.caller.alignment pre rights eager ready
  let trace := wrapperSuccessEvents (maskCPU g h)
  obtain ⟨d, args, e, link, n, aes, t, pack, jal, masked, view, stable, writes, perm,
      pc, sp, record, output, ptr, fixed, keep, payload⟩ :=
    linked_mask_from_header entry.platform run.view sys rights ram ready run.returned
      (entry.text pre rights) loan (plan.localList .mask) (plan.localTicks _ _) (plan.jumps .ctr)
      ((List.range trace.length).map plan.mask) (by rw [List.length_map, List.length_range]; rfl)
  refine ⟨n, t, ⟨_, events, _, trace⟩,
    ⟨a, b, c, d, e, aes, ⟨ops, setup⟩, ⟨ast, jump⟩, copy_path run, ⟨args, pack⟩, ⟨link, jal⟩, masked⟩,
    ⟨h, ⟨run.returned, pre.sp, ctx, ready, loan⟩, rfl, run.shape, rfl, rfl⟩,
    view, stable, writes, perm, ?_, pc, record, output, ptr.trans ctx, ?_, payload⟩
  · exact pre.mask ready q.ctx q.validStack q.stackCtx q.seeStack sp keep
  · intro r hr
    exact (fixed r hr).trans ((run.saved r (by rcases hr with rfl | rfl <;> decide)).trans
      (Fragment.header.fixed s r hr))

end Discv5.SendWhoareyou.RISCV64
