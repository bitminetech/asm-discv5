import ImportedProofs.Discv5SendWhoareyouX86_64.ZeroSchedule

namespace Discv5.SendWhoareyou.X86_64.SendPath

open X86 Crypto.Baseline Crypto.X86_64
open SendScalar (Body Footprint)

inductive Trace
  | body (kind : Body) (events : List Discv5.Action.X86_64.Access)
  | copy (events : List Discv5.Copy.X86_64.Observation)
  | zero (events : List Discv5.Zero.X86_64.Observation)

def Trace.length : Trace → Nat
  | .body _ accesses => accesses.length
  | .copy events => events.length
  | .zero events => events.length

def CodeBorrow (scope : BorrowScope) (base : Val) (n : Nat) : Prop :=
  ∀ i < n, scope.protected (base + BitVec.ofNat 64 i) ∧ ¬scope.exclusive (base + BitVec.ofNat 64 i)

def bodyAddress (base : Val) : Body → Val
  | .sendPacket => base
  | .reserveAction => Discv5.SendPacket.X86_64.actionPC base

inductive Chunk (scope : BorrowScope) (linked : Val) : Cpu → Trace → Cpu → Prop where
  | body {kind : Body} {stop : Val} {s out : Cpu} {events : List Discv5.Action.X86_64.Access}
      (run : SendScalar.Replay kind (bodyAddress linked kind) stop s events out)
      (resident : kind.loaded (bodyAddress linked kind) s.mem)
      (code : CodeBorrow scope (bodyAddress linked kind) kind.image.length)
      (access : ∀ e ∈ events, Footprint scope e) : Chunk scope linked s (.body kind events) out
  | copy {stop : Val} {s out : Cpu} {events : List Discv5.Copy.X86_64.Observation}
      (run : Discv5.Copy.X86_64.Retires (Discv5.SendPacket.X86_64.copyPC linked) stop s events out)
      (code : CodeBorrow scope (Discv5.SendPacket.X86_64.copyPC linked) Discv5.Copy.Image.x86_64.length)
      (access : ∀ e ∈ events, CallAccess scope (CopySchedule.Accesses e)) : Chunk scope linked s (.copy events) out
  | zero {stop : Val} {s out : Cpu} {events : List Discv5.Zero.X86_64.Observation}
      (run : Discv5.Zero.X86_64.Retires (Discv5.SendPacket.X86_64.zeroPC linked) stop s events out)
      (code : CodeBorrow scope (Discv5.SendPacket.X86_64.zeroPC linked) Discv5.Zero.X86_64.image.length)
      (access : ∀ e ∈ events, CallAccess scope (ZeroSchedule.Accesses e)) : Chunk scope linked s (.zero events) out

inductive ScheduledChunk {scope : BorrowScope} (env : Environment scope) (linked : Val) :
    Nat → Cpu → Trace → Cpu → Prop where
  | body {kind stop tick s events out} :
      SendScalar.Scheduled kind (bodyAddress linked kind) stop env tick s events out →
        ScheduledChunk env linked tick s (.body kind events) out
  | copy {stop tick s events out} :
      CopySchedule.Scheduled (Discv5.SendPacket.X86_64.copyPC linked) stop env tick s events out →
        ScheduledChunk env linked tick s (.copy events) out
  | zero {stop tick s events out} :
      ZeroSchedule.Scheduled (Discv5.SendPacket.X86_64.zeroPC linked) stop env tick s events out →
        ScheduledChunk env linked tick s (.zero events) out

theorem Chunk.frame {scope : BorrowScope} {linked : Val} {s out : Cpu} {trace : Trace} (path : Chunk scope linked s trace out) :
    ∀ p, ¬scope.exclusive p → out.mem.read p = s.mem.read p := by
  intro p outside
  cases path with
  | body run resident code access => exact run.frame resident (fun i h => (code i h).2) access p outside
  | copy run _ access => exact CopySchedule.frame run access p outside
  | zero run _ access => exact run.outside_preserved p (fun e h wrote => outside ((access e h).2.1 p wrote))

theorem Chunk.schedule {scope : BorrowScope} {linked : Val} {s out : Cpu} {trace : Trace} (path : Chunk scope linked s trace out)
    (env : Environment scope) (tick : Nat) (mem : Mem) (held : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ finalMem, ScheduledChunk env linked tick {s with mem := mem} trace {out with mem := finalMem} ∧
      KeepsBorrowed scope out.mem.read finalMem.read := by
  cases path with
  | body run resident code access =>
    obtain ⟨m, actual, stable, _⟩ := run.stable env resident
      (fun i h => (code i h).1) (fun i h => (code i h).2) access tick mem held
    exact ⟨m, .body actual, stable⟩
  | copy run code access =>
    obtain ⟨m, actual, stable⟩ := CopySchedule.stable run env (fun i h => (code i h).1) access tick mem held
    exact ⟨m, .copy actual, stable⟩
  | zero run code access =>
    obtain ⟨m, actual, stable⟩ := ZeroSchedule.stable run env (fun i h => (code i h).1) access tick mem held
    exact ⟨m, .zero actual, stable⟩

inductive Serial (scope : BorrowScope) (linked : Val) : Cpu → List Trace → Cpu → Prop where
  | nil (s : Cpu) : Serial scope linked s [] s
  | cons {s middle out : Cpu} {trace : Trace} {rest : List Trace} :
      Chunk scope linked s trace middle → Serial scope linked middle rest out → Serial scope linked s (trace :: rest) out

inductive Scheduled {scope : BorrowScope} (env : Environment scope) (linked : Val) :
    Nat → Cpu → List Trace → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Scheduled env linked tick s [] s
  | cons {tick : Nat} {s middle out : Cpu} {trace : Trace} {rest : List Trace} :
      ScheduledChunk env linked tick s trace middle → Scheduled env linked (tick + trace.length) middle rest out →
        Scheduled env linked tick s (trace :: rest) out

theorem Serial.append {scope : BorrowScope} {linked : Val} {s mid out : Cpu} {a b : List Trace}
    (left : Serial scope linked s a mid) (right : Serial scope linked mid b out) :
    Serial scope linked s (a ++ b) out := by
  induction left with
  | nil => exact right
  | cons first _ ih => exact .cons first (ih right)

theorem Serial.frame {scope : BorrowScope} {linked : Val} {s out : Cpu} {trace : List Trace}
    (run : Serial scope linked s trace out) (p : Val) (outside : ¬scope.exclusive p) : out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | cons first _ ih => exact ih.trans (first.frame p outside)

theorem Serial.schedule {scope : BorrowScope} {linked : Val} {s out : Cpu} {trace : List Trace}
    (run : Serial scope linked s trace out) (env : Environment scope) (tick : Nat) (mem : Mem)
    (held : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ finalMem, Scheduled env linked tick {s with mem := mem} trace {out with mem := finalMem} ∧
      KeepsBorrowed scope out.mem.read finalMem.read := by
  induction run generalizing tick mem with
  | nil => exact ⟨mem, .nil _ _, held⟩
  | cons first _ ih =>
    obtain ⟨nextMem, scheduled, nextHeld⟩ := first.schedule env tick mem held
    obtain ⟨finalMem, remaining, finalHeld⟩ := ih _ _ nextHeld
    exact ⟨finalMem, .cons scheduled remaining, finalHeld⟩

end Discv5.SendWhoareyou.X86_64.SendPath
