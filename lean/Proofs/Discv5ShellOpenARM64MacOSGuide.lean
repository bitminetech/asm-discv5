import Requirements.Discv5ShellOpenARM64MacOSEntry

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS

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
  | .gpr 24 => host.tls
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
  | 25 => p.tag == 4
  | 28 | 36 => p.tag != 6
  | 32 => failed q.socket
  | 44 => failed q.dual
  | 53 => failed q.bind
  | 60 => failed q.name
  | _ => false

def targetPC (p : Layout) (q : Replies) (i : Slot) (pc : Address) : Instr → Address
  | .b delta | .bl delta => pc + delta
  | .bCond _ delta | .tbz _ _ _ _ delta => pc + (if branchTaken p q i then delta else 4)
  | .ret _ => p.stop
  | _ => pc + 4

def SocketShape (p : Layout) (s : State) : Prop :=
  s.readReg64 .x0 = p.source ∧ s.readReg64 .x2 = p.sp - 208 + 64 ∧
    s.readReg64 .x1 = p.tag ∧ Discv5.ShellSockaddr.ARM64.tag s = p.tag

def NameShape (p : Layout) (q : Replies) (s : State) : Prop :=
  s.readReg64 .x0 = p.sp - 208 + 64 ∧ s.readReg64 .x1 = p.event + 24 ∧
  ∃ addr, q.name = .ok addr ∧ Discv5.ShellEndpoint.ARM64.familyTag .macos s = addr.family ∧
    (addr.family = 10#16 →
      s.mem.read64 (s.readReg64 .x0 + 8#64) = addr.ipv6Low ∧
      s.mem.read64 (s.readReg64 .x0 + 16#64) = addr.ipv6High)

def loaderTrace (base sp : Address) (op : Operation) : List Observation :=
  let a := stub base op
  let h := helper base op
  let r := resolverCode base
  [.user ⟨a, none, none⟩, .user ⟨a+4, some (pointer base op,8), none⟩, .user ⟨a+8, none, none⟩] ++
    if host.unresolved op then
      [.user ⟨h, some (h+8,4), none⟩, .user ⟨h+4, none, none⟩,
       .user ⟨r, none, none⟩, .user ⟨r+4, none, none⟩, .user ⟨r+8, none, some (sp-16,16)⟩,
       .user ⟨r+12, none, none⟩, .user ⟨r+16, some (resolverSlot base,8), none⟩,
       .user ⟨r+20, none, none⟩, .resolve host.resolver (sp-16) (pointer base op) (key base)
         (route .pinned op).index]
    else []

def Call.operation : Call → Operation
  | .errnoAddress => .errnoAddress
  | .socket .. => .socket
  | .setOption .. => .setOption
  | .bind .. => .bind
  | .name .. => .name
  | .close .. => .close

def UntouchedSlot (owner s t : State) (op : Operation) : Prop :=
  t.mem.read64 (pointer owner.pc op) = s.mem.read64 (pointer owner.pc op)

/-- Strengthen the constructed witness only. Finished executions are
still quantified over the unrestricted fetched replay relation. -/
inductive Guided (owner : State) (c : Environment) :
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
  | native {s t final : State} {trace events effects} (op : Operation)
      (pc : s.pc = stub owner.pc op) (live : s.pc ≠ continuation owner)
      (route : Dispatch owner c op s events t) (entry : ApiEntry owner t op)
      (located : events = loaderTrace owner.pc (localBase owner) op)
      (other : ∀ k, k ≠ op → UntouchedSlot owner s (resume c op t) k)
      (tail : Guided owner c (resume c op t) trace effects final) :
      Guided owner c s (events ++ .native t.pc host.tls (arguments t op) :: trace)
        (observed c.toExchange op (arguments t op) :: effects) final
  | sockaddr {s t final : State} {trace events effects}
      (whereAt : s.pc = sockaddrBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 49) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellSockaddr.ARM64.Entry .macos s)
      (source : ReadLoan owner s (s.readReg64 .x0) 32)
      (target : WriteLoan owner s (s.readReg64 .x2) 32)
      (shape : SocketShape (layout owner) s)
      (child : Discv5.ShellSockaddr.ARM64.Completed .macos s.pc (continuation s) s events t)
      (tail : Guided owner c t trace effects final) :
      Guided owner c s (events.map .sockaddr ++ trace) effects final
  | endpoint {s t final : State} {trace events effects}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 64) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .macos s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (shape : NameShape (layout owner) c.replies s)
      (child : Discv5.ShellEndpoint.ARM64.Completed .macos s.pc (continuation s) s events t)
      (tail : Guided owner c t trace effects final) :
      Guided owner c s (events.map .endpoint ++ trace) effects final

theorem Guided.replay {owner c s t trace effects} (run : Guided owner c s trace effects t) :
    Replay owner c s trace effects t := by
  induction run with
  | done => exact .done _
  | ordinary i instr fetch live user loan _ _ step tail ih =>
    exact .ordinary i instr fetch live user loan step ih
  | native op pc live route entry _ _ tail ih => exact .native op pc live route entry ih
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
  | native op pc live route entry located other tail ih =>
    simpa only [List.append_assoc, List.cons_append] using
      Guided.native op pc live route entry located other (ih second)
  | sockaddr start live link stack checked source target shape child tail ih =>
    simpa only [List.append_assoc] using Guided.sockaddr start live link stack checked source target shape child (ih second)
  | endpoint start live link stack checked source target shape child tail ih =>
    simpa only [List.append_assoc] using Guided.endpoint start live link stack checked source target shape child (ih second)

end Discv5.ShellOpen.ARM64.MacOS
