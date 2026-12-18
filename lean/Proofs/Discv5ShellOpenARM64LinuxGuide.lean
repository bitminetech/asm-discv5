import Requirements.Discv5ShellOpenARM64LinuxEntry

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux

/-- A projection with no saved register values, unused bytes, or prior
contents of any writable region. It is derived from an actual execution. -/
structure Layout where
  pc : Address
  stop : Address
  sp : Address
  source : Address
  ctx : Address
  event : Address
  tag : Address

def layout (s : State) : Layout :=
  ⟨s.pc, continuation s, s.sp, (input s).base, (context s).base, (eventStorage s).base,
    Discv5.ShellSockaddr.ARM64.tag s⟩

def Layout.base (p : Layout) : Reg → Address
  | .sp => p.sp - 208
  | .gpr 19 => p.source
  | .gpr 20 => p.ctx
  | .gpr 21 => p.event
  | .gpr 9 => p.event + 24
  | _ => 0

def Layout.address (p : Layout) : AddrMode → Address
  | .Offset r off => p.base r + off
  | .PostIndex r _ => p.base r
  | .PreIndex .sp off => p.sp + off
  | _ => 0

def Located (p : Layout) (s : State) : Instr → Prop
  | .ldr _ _ _ _ mode | .str _ _ mode | .ldp _ _ _ _ mode | .stp _ _ _ mode =>
    (evalAddrMode s mode).1 = p.address mode
  | _ => True

def failed {α} : Reply α → Bool
  | .ok _ => false
  | .error _ => true

def branchTaken (p : Layout) (q : Replies) (i : Slot) : Bool :=
  match i.val with
  | 23 => p.tag == 4
  | 26 | 36 => p.tag != 6
  | 32 => failed q.socket
  | 46 => failed q.dual
  | 57 => failed q.bind
  | 66 => failed q.name
  | _ => false

def targetPC (p : Layout) (q : Replies) (i : Slot) (pc : Address) : Instr → Address
  | .b delta | .bl delta => pc + delta
  | .bCond _ delta => pc + (if branchTaken p q i then delta else 4)
  | .ret _ => p.stop
  | _ => pc + 4

def SocketShape (p : Layout) (s : State) : Prop :=
  s.readReg64 .x0 = p.source ∧ s.readReg64 .x2 = p.sp - 208 + 64 ∧
    s.readReg64 .x1 = p.tag ∧ Discv5.ShellSockaddr.ARM64.tag s = p.tag

def NameShape (p : Layout) (q : Replies) (s : State) : Prop :=
  s.readReg64 .x0 = p.sp - 208 + 64 ∧ s.readReg64 .x1 = p.event + 24 ∧
  ∃ addr, q.name = .ok addr ∧ Discv5.ShellEndpoint.ARM64.familyTag .linux s = addr.family ∧
    (addr.family = 10#16 →
      s.mem.read64 (s.readReg64 .x0 + 8#64) = addr.ipv6Low ∧
      s.mem.read64 (s.readReg64 .x0 + 16#64) = addr.ipv6High)

/-- Strengthen the constructed witness only. Finished executions are
still quantified over the unrestricted fetched replay relation. -/
inductive Guided (owner : State) (c : Exchange) :
    State → List Observation → List Receipt → State → Prop where
  | done (s) : Guided owner c s [] [] s
  | ordinary {s t final : State} {trace effects}
      (i : Slot) (instr : Instr)
      (inCode : Fetches owner.pc s i instr) (live : s.pc ≠ continuation owner)
      (userInstruction : instr ≠ .system false 0)
      (loan : UserLoan owner s instr)
      (located : Located (layout owner) s instr)
      (progress : t.pc = targetPC (layout owner) c.replies i s.pc instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : Guided owner c t trace effects final) :
      Guided owner c s (observe i instr s :: trace) effects final
  | trap {s final : State} {trace effects} (op : Operation)
      (inCode : Fetches owner.pc s (trapSlot op) (.system false 0)) (live : s.pc ≠ continuation owner)
      (loan : TrapLoan owner s op)
      (tail : Guided owner c (resume c op s) trace effects final) :
      Guided owner c s (.trap s.pc (arguments s op) :: trace) (observed c s op :: effects) final
  | sockaddr {s t final : State} {trace events effects}
      (whereAt : s.pc = sockaddrBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 51) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellSockaddr.ARM64.Entry .linux s)
      (source : ReadLoan owner s (s.readReg64 .x0) 32)
      (target : WriteLoan owner s (s.readReg64 .x2) 32)
      (shape : SocketShape (layout owner) s)
      (child : Discv5.ShellSockaddr.ARM64.Completed .linux s.pc (continuation s) s events t)
      (tail : Guided owner c t trace effects final) :
      Guided owner c s (events.map .sockaddr ++ trace) effects final
  | endpoint {s t final : State} {trace events effects}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 70) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (shape : NameShape (layout owner) c.replies s)
      (child : Discv5.ShellEndpoint.ARM64.Completed .linux s.pc (continuation s) s events t)
      (tail : Guided owner c t trace effects final) :
      Guided owner c s (events.map .endpoint ++ trace) effects final

theorem Guided.replay {owner c s t trace effects} (run : Guided owner c s trace effects t) :
    Replay owner c s trace effects t := by
  induction run with
  | done => exact .done _
  | ordinary i instr fetch live user loan _ _ step tail ih =>
    exact .ordinary i instr fetch live user loan step ih
  | trap op fetched live loan tail ih => exact .trap op fetched live loan ih
  | sockaddr pc live link stack checked source target _ child tail ih =>
    exact .sockaddr pc live link stack checked source target child ih
  | endpoint pc live link stack checked source target _ child tail ih =>
    exact .endpoint pc live link stack checked source target child ih

theorem Guided.append {owner c s t final trace more effects later}
    (first : Guided owner c s trace effects t)
    (second : Guided owner c t more later final) :
    Guided owner c s (trace ++ more) (effects ++ later) final := by
  induction first with
  | done => exact second
  | ordinary i instr fetched live userInstruction loan located progress step tail ih =>
    exact .ordinary i instr fetched live userInstruction loan located progress step (ih second)
  | trap op fetched live loan tail ih => exact .trap op fetched live loan (ih second)
  | sockaddr start live link stack checked source target shape child tail ih =>
    simpa only [List.append_assoc] using Guided.sockaddr start live link stack checked source target shape child (ih second)
  | endpoint start live link stack checked source target shape child tail ih =>
    simpa only [List.append_assoc] using Guided.endpoint start live link stack checked source target shape child (ih second)

end Discv5.ShellOpen.ARM64.Linux
