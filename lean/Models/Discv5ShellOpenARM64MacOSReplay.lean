import Models.Discv5ShellOpenARM64MacOSHost

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS

variable [host : Host]

inductive Observation
  | user (access : Discv5.ShellSockaddr.ARM64.Observation)
  | sockaddr (access : Discv5.ShellSockaddr.ARM64.Observation)
  | endpoint (access : Discv5.ShellSockaddr.ARM64.Observation)
  | resolve (pc stack slot cookie : Address) (index : Nat)
  | native (pc tls : Address) (call : Call)
  deriving DecidableEq

def observe (_ : Slot) (instr : Instr) (s : State) : Observation :=
  .user (Discv5.ShellSockaddr.ARM64.observe instr s)

def Fetches (base : Address) (s : State) (i : Slot) (instr : Instr) : Prop :=
  s.status = .Running ∧ s.pc = pcAt base i ∧ decoded i = some instr ∧
    (userProgram base).fetchMem s.mem s.pc = some instr

def LoaderLoan (owner s : State) : Instr → Prop
  | .ldrLit width _ _ delta => ReadLoan owner s (s.pc + delta) (width.bits / 8)
  | .ldr _ width _ _ mode => ReadLoan owner s (evalAddrMode s mode).1 width.bytes
  | .stp width _ _ mode => SystemLoan owner s (evalAddrMode s mode).1 (width.bits / 4)
  | _ => True

def loaderAccess (s : State) : Instr → Discv5.ShellSockaddr.ARM64.Observation
  | .ldrLit width _ _ delta => ⟨s.pc, some (s.pc + delta, width.bits / 8), none⟩
  | instr => Discv5.ShellSockaddr.ARM64.observe instr s

/-- Decode shapes for the linked Mach-O stub and shared helper. Each
step must also fetch the exact instruction at the current address. -/
inductive LoaderInstruction : Instr → Prop where
  | address16 (d) : LoaderInstruction (.adr true (.gpr 16) d)
  | address17 (d) : LoaderInstruction (.adr true (.gpr 17) d)
  | load (d) : LoaderInstruction (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) d))
  | jump : LoaderInstruction (.br (.gpr 16))
  | index : LoaderInstruction (.ldrLit .W32 false (.gpr 16) 8)
  | direct (d) : LoaderInstruction (.b d)
  | cookie : LoaderInstruction (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false)
  | save : LoaderInstruction (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16)))

/-- Each stub, helper, and shared binder instruction is fetched and evaluated
in the same physical state as the caller. The inline bind index is data. -/
inductive LoaderRun (owner : State) : Nat → State → List Observation → State → Prop where
  | done (s) : LoaderRun owner 0 s [] s
  | next {s t u : State} {n trace} (instr : Instr)
      (running : s.status = .Running) (live : s.pc ≠ continuation owner)
      (code : InLoan (executableRegions owner) s.pc 4)
      (fetch : (userProgram owner.pc).fetchMem s.mem s.pc = some instr)
      (decodedShape : LoaderInstruction instr)
      (loan : LoaderLoan owner s instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : LoaderRun owner n t trace u) :
      LoaderRun owner (n + 1) s (.user (loaderAccess s instr) :: trace) u

structure ResolverEntry (owner s : State) (op : Operation) : Prop where
  running : s.status = .Running
  target : s.pc = host.resolver
  stack : s.sp = localBase owner - 16
  aligned : s.sp.toNat % 16 = 0
  index : s.mem.read64 s.sp = BitVec.ofNat 64 (route .pinned op).index
  cookie : s.mem.read64 (s.sp + 8) = key owner.pc
  read : ReadLoan owner s s.sp 16
  write : SystemLoan owner s (pointer owner.pc op) 8

inductive Dispatch (owner : State) (c : Environment) (op : Operation) :
    State → List Observation → State → Prop where
  | bound {s t trace} (ready : host.unresolved op = false)
      (run : LoaderRun owner 3 s trace t) : Dispatch owner c op s trace t
  | lazy {s t trace} (pending : host.unresolved op = true)
      (run : LoaderRun owner 11 s trace t) (attach : ResolverEntry owner t op) :
      Dispatch owner c op s (trace ++ [.resolve t.pc t.sp (pointer owner.pc op)
        (key owner.pc) (route .pinned op).index]) (resolved owner.pc c op t)

structure ApiEntry (owner s : State) (op : Operation) : Prop where
  running : s.status = .Running
  target : s.pc = host.exportPC op
  link : continuation s = pcAt owner.pc (linkSlot op)
  stack : s.sp = localBase owner
  aligned : s.sp.toNat % 16 = 0
  loan : NativeLoan owner s op
  errno : SystemLoan owner s host.tls 4

inductive Replay (owner : State) (c : Environment) :
    State → List Observation → List Receipt → State → Prop where
  | done (s) : Replay owner c s [] [] s
  | ordinary {s t final : State} {trace effects}
      (i : Slot) (instr : Instr)
      (inCode : Fetches owner.pc s i instr) (live : s.pc ≠ continuation owner)
      (userInstruction : instr ≠ .system false 0)
      (loan : UserLoan owner s instr)
      (step : (userProgram owner.pc).evalInst instr s = t)
      (tail : Replay owner c t trace effects final) :
      Replay owner c s (observe i instr s :: trace) effects final
  | native {s t final : State} {trace events effects} (op : Operation)
      (pc : s.pc = stub owner.pc op) (live : s.pc ≠ continuation owner)
      (route : Dispatch owner c op s events t) (entry : ApiEntry owner t op)
      (tail : Replay owner c (resume c op t) trace effects final) :
      Replay owner c s (events ++ .native t.pc host.tls (arguments t op) :: trace)
        (observed c.toExchange op (arguments t op) :: effects) final
  | sockaddr {s t final : State} {trace events effects}
      (whereAt : s.pc = sockaddrBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 49) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellSockaddr.ARM64.Entry .macos s)
      (source : ReadLoan owner s (s.readReg64 .x0) 32)
      (target : WriteLoan owner s (s.readReg64 .x2) 32)
      (child : Discv5.ShellSockaddr.ARM64.Completed .macos s.pc (continuation s) s events t)
      (tail : Replay owner c t trace effects final) :
      Replay owner c s (events.map .sockaddr ++ trace) effects final
  | endpoint {s t final : State} {trace events effects}
      (whereAt : s.pc = endpointBase owner.pc) (live : s.pc ≠ continuation owner)
      (link : continuation s = pcAt owner.pc 64) (stack : s.sp = localBase owner)
      (checked : Discv5.ShellEndpoint.ARM64.Entry .macos s)
      (source : ReadLoan owner s (s.readReg64 .x0) 24)
      (target : WriteLoan owner s (s.readReg64 .x1) 32)
      (child : Discv5.ShellEndpoint.ARM64.Completed .macos s.pc (continuation s) s events t)
      (tail : Replay owner c t trace effects final) :
      Replay owner c s (events.map .endpoint ++ trace) effects final

def Finished (s : State) (c : Environment) (t : State) (trace : List Observation)
    (effects : List Receipt) : Prop := Replay s c s trace effects t ∧ t.pc = continuation s

theorem Replay.append {owner c s t final trace more effects later}
    (first : Replay owner c s trace effects t)
    (second : Replay owner c t more later final) :
    Replay owner c s (trace ++ more) (effects ++ later) final := by
  induction first with
  | done => exact second
  | ordinary i instr fetched live userInstruction loan step tail ih =>
    exact .ordinary i instr fetched live userInstruction loan step (ih second)
  | native op pc live route entry tail ih =>
    simpa only [List.append_assoc, List.cons_append] using Replay.native op pc live route entry (ih second)
  | sockaddr start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.sockaddr start live link stack checked source target child (ih second)
  | endpoint start live link stack checked source target child tail ih =>
    simpa only [List.append_assoc] using Replay.endpoint start live link stack checked source target child (ih second)

end Discv5.ShellOpen.ARM64.MacOS
