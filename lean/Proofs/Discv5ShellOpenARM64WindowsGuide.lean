import Requirements.Discv5ShellOpenARM64WindowsEntry

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows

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
  target : Operation → Address

def layout (s : State) : Layout :=
  ⟨s.pc, continuation s, s.sp, (input s).base, (context s).base, (eventStorage s).base,
    Discv5.ShellSockaddr.ARM64.tag s, api s⟩

def Layout.base (p : Layout) : Reg → Address
  | .sp => p.sp - 624
  | .gpr 19 => p.source
  | .gpr 20 => p.ctx
  | .gpr 21 => p.event
  | .gpr 9 => p.event + 24
  | _ => 0

def Layout.address (p : Layout) : AddrMode → Address
  | .Offset r off => p.base r + off
  | .PostIndex .sp _ => p.sp - 64
  | .PostIndex r _ => p.base r
  | .PreIndex .sp off => p.sp + off
  | _ => 0

def Located (p : Layout) (s : State) : Instr → Prop
  | .ldp _ _ _ _ (.Offset .sp off) | .stp _ _ _ (.Offset .sp off) =>
    s.sp + off = p.sp - 64 + off
  | .ldr _ _ _ _ mode | .str _ _ mode | .ldp _ _ _ _ mode | .stp _ _ _ mode =>
    (evalAddrMode s mode).1 = p.address mode
  | _ => True

def failed {α} : Reply α → Bool
  | .ok _ => false
  | .error _ => true

def branchTaken (p : Layout) (q : Replies) (i : Slot) : Bool :=
  match i.val with
  | 24 | 42 => p.tag == 4
  | 26 | 52 => p.tag != 6
  | 30 => !(failed q.startup)
  | 38 => match q.startup with
    | .ok v => v != 0x202
    | .error _ => false
  | 48 => failed q.socket
  | 60 => failed q.dual
  | 68 => failed q.nonblocking
  | 77 => failed q.bind
  | 84 => failed q.name
  | 94 => q.close.result == 0
  | _ => false

def targetPC (p : Layout) (q : Replies) (i : Slot) (pc : Address) : Instr → Address
  | .b delta | .bl delta => pc + delta
  | .bCond _ delta | .cbz _ _ _ delta => pc + (if branchTaken p q i then delta else 4)
  | .ret _ => p.stop
  | _ => pc + 4

def SocketShape (p : Layout) (s : State) : Prop :=
  s.readReg64 .x0 = p.source ∧ s.readReg64 .x2 = p.sp - 624 ∧
    s.readReg64 .x1 = p.tag ∧ Discv5.ShellSockaddr.ARM64.tag s = p.tag

def NameShape (p : Layout) (q : Replies) (s : State) : Prop :=
  s.readReg64 .x0 = p.sp - 624 ∧ s.readReg64 .x1 = p.event + 24 ∧
  ∃ addr, q.name = .ok addr ∧ Discv5.ShellEndpoint.ARM64.familyTag .windows s = addr.family ∧
    (addr.family = 10#16 →
      s.mem.read64 (s.readReg64 .x0 + 8#64) = addr.ipv6Low ∧
      s.mem.read64 (s.readReg64 .x0 + 16#64) = addr.ipv6High)

/-- The additional facts constrain the constructed witness alone.
Arbitrary completed runs use Replay without these projections. -/
inductive Directed (owner : State) (c : Environment) :
    State → List Observation → List Receipt → State → Option UInt32 → Option UInt32 → Prop where
  | done (s) {old} : Directed owner c s [] [] s old old
  | ordinary {s t final : State} {trace effects} {old last : Option UInt32}
      (i : Slot) (instr : Instr)
      (inCode : Fetches owner.pc s i instr) (live : s.pc ≠ continuation owner)
      (userInstruction : instr ≠ .system false 0)
      (loan : UserLoan owner s instr)
      (located : Located (layout owner) s instr)
      (progress : t.pc = targetPC (layout owner) c.replies i s.pc instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : Directed owner c t trace effects final old last) :
      Directed owner c s (observe i instr s :: trace) effects final old last
  | stub {s t final : State} {trace effects} {old last : Option UInt32} (op : Operation) (i : Fin 3)
      (instr : StubFetch owner.pc s op i) (live : s.pc ≠ continuation owner)
      (loan : UserLoan owner s (stubInstruction op i))
      (address : i.val = 1 → s.readReg64 (.gpr 16) + iatOffset op = iatSlot op owner.pc)
      (progress : t.pc = if i.val = 2 then api owner op else s.pc + 4)
      (step : (userProgram owner.pc).evalInst (stubInstruction op i) s = t)
      (tail : Directed owner c t trace effects final old last) :
      Directed owner c s (stubObserve op i s :: trace) effects final old last
  | native {s final : State} {trace effects} {old last : Option UInt32} (op : Operation)
      (running : s.status = .Running) (whereAt : s.pc = api owner op) (live : s.pc ≠ continuation owner)
      (link : Linked owner s op) (stack : s.sp = localBase owner)
      (loan : NativeLoan owner s op) (licensed : op = .lastError ↔ old.isSome = true)
      (tail : Directed owner c (resume c op old s) trace effects final (pending c.replies op) last) :
      Directed owner c s (.native s.pc (arguments s op) :: trace)
        (observed c.toExchange old op (arguments s op) :: effects) final old last
  | sockaddr {s t final : State} {trace events effects} {old last : Option UInt32}
      (whereAt : s.pc = sockaddrBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 73) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellSockaddr.ARM64.Entry .windows s)
      (source : ReadLoan owner s (s.readReg64 .x0) 32)
      (target : WriteLoan owner s (s.readReg64 .x2) 32)
      (shape : SocketShape (layout owner) s)
      (child : Discv5.ShellSockaddr.ARM64.Completed .windows s.pc (continuation s) s events t)
      (tail : Directed owner c t trace effects final old last) :
      Directed owner c s (events.map .sockaddr ++ trace) effects final old last
  | endpoint {s t final : State} {trace events effects} {old last : Option UInt32}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 88) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .windows s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (shape : NameShape (layout owner) c.replies s)
      (child : Discv5.ShellEndpoint.ARM64.Completed .windows s.pc (continuation s) s events t)
      (tail : Directed owner c t trace effects final old last) :
      Directed owner c s (events.map .endpoint ++ trace) effects final old last

abbrev Guided (owner : State) (c : Environment) (s : State) (tr : List Observation)
    (eff : List Receipt) (t : State) := Directed owner c s tr eff t none none

theorem Directed.replay {owner c s t trace effects old last}
    (run : Directed owner c s trace effects t old last) : Replay owner c s trace effects t old last := by
  induction run with
  | done => exact .done _
  | ordinary i instr fetch live user loan _ _ step tail ih =>
    exact .ordinary i instr fetch live user loan step ih
  | stub op i fetch live loan _ _ step tail ih => exact .stub op i fetch live loan step ih
  | native op running pc live link stack loan licensed tail ih =>
    exact .native op running pc live link stack loan licensed ih
  | sockaddr pc live link stack checked source target _ child tail ih =>
    exact .sockaddr pc live link stack checked source target child ih
  | endpoint pc live link stack checked source target _ child tail ih =>
    exact .endpoint pc live link stack checked source target child ih

theorem Directed.append {owner c s t final trace more effects later old middle last}
    (first : Directed owner c s trace effects t old middle)
    (second : Directed owner c t more later final middle last) :
    Directed owner c s (trace ++ more) (effects ++ later) final old last := by
  induction first with
  | done => exact second
  | ordinary i instr fetched live userInstruction loan located progress step tail ih =>
    exact .ordinary i instr fetched live userInstruction loan located progress step (ih second)
  | stub op i fetch live loan address progress step tail ih =>
    exact .stub op i fetch live loan address progress step (ih second)
  | native op running pc live link stack loan licensed tail ih =>
    exact .native op running pc live link stack loan licensed (ih second)
  | sockaddr start live link stack checked source target shape child tail ih =>
    simpa only [List.append_assoc] using Directed.sockaddr start live link stack checked source target shape child (ih second)
  | endpoint start live link stack checked source target shape child tail ih =>
    simpa only [List.append_assoc] using Directed.endpoint start live link stack checked source target shape child (ih second)

end Discv5.ShellOpen.ARM64.Windows
