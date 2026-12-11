import Proofs.Discv5ShellSendARM64MacOSPrefix

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr (sockaddr)
open Discv5.ShellSockaddr.ARM64 (Segment)

set_option maxRecDepth 7000

/-- In the audited macOS 15.6 launch environment, dyld applies both
classic bind records before entry. The binding mode is loader state. -/
structure RuntimeEntry (loader : Loader) (table : DescriptorTable) (socket : Socket)
    (action : Action) (s : State) : Prop where
  base : Entry loader table socket action s
  initialized : ∀ name, loader.binding name = .resolved

def InitializedFrame (loader : Loader) (s t : State) : Prop :=
  (∀ a, ¬writable s a → ¬(errnoStorage loader).Contains a →
    t.mem.cells a = s.mem.cells a) ∧
  (∀ a, t.mem.perm a = s.mem.perm a)

def InitializedImportTrace : Prop :=
  ∀ {loader table socket action s}, RuntimeEntry loader table socket action s →
    ∀ name, importTrace loader s name = stubTrace s.pc name

def sentCalls (trace : List Observation) : List SendCall :=
  trace.filterMap fun o => match o with | .send _ call => some call | _ => none

def errnoCalls (trace : List Observation) : Nat :=
  (trace.filter fun o => match o with | .errno .. => true | _ => false).length

def Delivered (table : DescriptorTable) (socket : Socket) (act : Action) (trace : List Observation)
    (effects : List SendEffect) : Prop :=
  Owns table socket ∧ sentCalls trace = effects.map SendEffect.call ∧
  ∃ event, Result .macos socket act 0 event (decodedEffects socket effects) ∧
    errnoCalls trace = match route .macos socket act with
      | .rejected _ => 0
      | .issue _ => match effects with
        | [e] => match e.completion with | .accepted _ => 0 | .rejected _ => 1
        | _ => 0

def ReturningPublic : Prop :=
  ∀ loader peer table peerTable socket other act next s u t v trace alternate effects otherEffects
      (env otherEnv : Environment),
    RuntimeEntry loader table socket act s → RuntimeEntry peer peerTable other next u →
    env.Ready socket act → otherEnv.Ready other next →
    PublicEq loader peer s u socket other act next env.completion otherEnv.completion →
    Finished env loader s t trace effects → Finished otherEnv peer u v alternate otherEffects →
    trace = alternate

def ReturningDisclosure : Prop :=
  ∀ loader peer table peerTable socket other act next s u t v trace alternate effects otherEffects
      (env otherEnv : Environment),
    RuntimeEntry loader table socket act s → RuntimeEntry peer peerTable other next u →
    env.Ready socket act → otherEnv.Ready other next →
    PublicEq loader peer s u socket other act next env.completion otherEnv.completion →
    Finished env loader s t trace effects → Finished otherEnv peer u v alternate otherEffects →
    trace = alternate ∧ t.readReg64 .x0 = v.readReg64 .x0 ∧
      ∃ event, encodeEvent s t event ∧ encodeEvent u v event ∧ MemoryFrame loader s t ∧ MemoryFrame peer u v

def ReturningConcurrency : Prop :=
  ∀ {loader table socket act s mid t before after first later phase final}
    {env : Environment}
    (_entry : RuntimeEntry loader table socket act s) (_ready : env.Ready socket act)
    (_prefixRun : Replay env loader s.pc (continuation s) .idle s before first phase mid)
    (_suffixRun : Replay env loader s.pc (continuation s) phase mid after later final t)
    (_returned : t.pc = continuation s) (a : Address) (byte : BitVec 8) (_peer : PeerByte loader s act a),
    Replay env loader s.pc (continuation s) .idle (patch s a byte) before first phase (patch mid a byte) ∧
      Replay env loader s.pc (continuation s) phase (patch mid a byte) after later final (patch t a byte)

def ChildConcurrency : Prop :=
  ∀ {loader table socket act s start mid finish t phase final
    callerBefore callerAfter childBefore childAfter first later} {env : Environment}
    (_entry : RuntimeEntry loader table socket act s) (_ready : env.Ready socket act)
    (_prefixRun : Replay env loader s.pc (continuation s) .idle s callerBefore first phase start)
    (_childPC : start.pc = childBase s.pc) (_childAway : start.pc ≠ continuation s)
    (_childPrefix : Segment .macos (childBase s.pc) (childReturn s.pc) start childBefore mid)
    (_childSuffix : Segment .macos (childBase s.pc) (childReturn s.pc) mid childAfter finish)
    (_childReturned : finish.pc = childReturn s.pc)
    (_suffixRun : Replay env loader s.pc (continuation s) phase finish callerAfter later final t)
    (_returned : t.pc = continuation s) (a : Address) (byte : BitVec 8) (_peer : PeerByte loader s act a),
    Replay env loader s.pc (continuation s) .idle (patch s a byte) callerBefore first phase (patch start a byte) ∧
      Segment .macos (childBase s.pc) (childReturn s.pc) (patch start a byte) childBefore (patch mid a byte) ∧
      Segment .macos (childBase s.pc) (childReturn s.pc) (patch mid a byte) childAfter (patch finish a byte) ∧
      Replay env loader s.pc (continuation s) phase (patch finish a byte) callerAfter later final (patch t a byte)

def CancelledConcurrency : Prop :=
  ∀ {loader table socket dest payload s trace timing}
    {env : Environment} (_entry : RuntimeEntry loader table socket (.send dest payload) s)
    (_terminal : Terminal loader env socket dest payload s timing trace timing.effects)
    (a : Address) (byte : BitVec 8) (_peer : PeerByte loader s (.send dest payload) a),
    ∃ before atSend, Replay env loader s.pc (continuation s) .idle (patch s a byte) before [] .idle atSend ∧
      atSend.pc = loader.api .sendto ∧ trace = before ++ [.send atSend.pc (arguments atSend)] ∧
      (arguments atSend).Permitted atSend.mem

def ResolvedSample : Prop :=
  ∀ (base : Address) (loader : Loader) (name : Import) (u : State)
    (_readable : u.mem.canRead (lazySlot base name) 8 = true),
    let current := resolveSlot base loader name (stubPage base name u)
    (program base).evalInst (stubInstructions name)[1]! current =
      ((current.writeReg64 (.gpr 16) (loader.api name)).setPC (sitePC (stubPC base name) 2))

def CancelledPublic : Prop :=
  ∀ {loader peer table peerTable socket other dest target payload bytes s u
    trace alternate timing} {env otherEnv : Environment}
    (_entry : RuntimeEntry loader table socket (.send dest payload) s)
    (_peerEntry : RuntimeEntry peer peerTable other (.send target bytes) u)
    (_same : PublicEq loader peer s u socket other (.send dest payload) (.send target bytes)
      (.accepted 0) (.accepted 0))
    (_nonempty : (sockaddr .macos socket.family dest).length ≠ 0)
    (_peerNonempty : (sockaddr .macos other.family target).length ≠ 0)
    (_terminal : Terminal loader env socket dest payload s timing trace timing.effects)
    (_peerTerminal : Terminal peer otherEnv other target bytes u timing alternate timing.effects),
    trace = alternate

def requirements : Requirements where
  image := image
  reference := ∀ loader table socket act env s t trace effects,
    RuntimeEntry loader table socket act s → env.Ready socket act → Finished env loader s t trace effects →
    ∃ event, encodeEvent s t event ∧
      Result .macos socket act (UInt64.ofBitVec (t.readReg64 .x0)) event (decodedEffects socket effects)
  abi := ∀ loader table socket act env s t trace effects,
    RuntimeEntry loader table socket act s → env.Ready socket act → Finished env loader s t trace effects →
    t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧ abiRegisters s t ∧ Ambient s t
  memorySafety :=
    (∀ loader table socket act env s t trace effects,
      RuntimeEntry loader table socket act s → env.Ready socket act → Finished env loader s t trace effects →
      (∀ e ∈ trace, Grant loader s act e) ∧ InitializedFrame loader s t) ∧
    (∀ loader table socket dest payload env s timing trace,
      RuntimeEntry loader table socket (.send dest payload) s →
      Terminal loader env socket dest payload s timing trace timing.effects →
      ∀ e ∈ trace, Grant loader s (.send dest payload) e)
  termination :=
    (∀ loader table socket act env s, RuntimeEntry loader table socket act s → env.Ready socket act →
      ∃ t trace effects, Finished env loader s t trace effects ∧ trace.length ≤ 91 ∧
        (∀ u other written, Finished env loader s u other written → u = t ∧ other = trace ∧ written = effects) ∧
        (∀ before, Prefix env loader s before → before.length ≤ 91)) ∧
    (∀ loader table socket dest payload env s timing,
      RuntimeEntry loader table socket (.send dest payload) s →
      (sockaddr .macos socket.family dest).length ≠ 0 →
      ∃ trace, Terminal loader env socket dest payload s timing trace timing.effects ∧ trace.length ≤ 67)
  concurrency := ReturningConcurrency ∧ ChildConcurrency ∧ CancelledConcurrency ∧ ResolvedSample ∧ InitializedImportTrace
  publicTrace := ReturningPublic ∧ CancelledPublic
  disclosure := ReturningDisclosure ∧ CancelledPublic
  timing := ∀ (cost : Observation → Nat) loader peer table peerTable socket other act next s u t v
      trace alternate effects otherEffects (env otherEnv : Environment),
    RuntimeEntry loader table socket act s → RuntimeEntry peer peerTable other next u → env.Ready socket act →
    otherEnv.Ready other next →
    PublicEq loader peer s u socket other act next env.completion otherEnv.completion →
    Finished env loader s t trace effects → Finished otherEnv peer u v alternate otherEffects →
    (trace.map cost).sum = (alternate.map cost).sum
  effects :=
    (∀ loader table socket act env s t trace effects, RuntimeEntry loader table socket act s →
      env.Ready socket act → Finished env loader s t trace effects →
      Delivered table socket act trace effects ∧
        (∀ descriptor replacement, PeerMayReplace socket descriptor →
          Delivered (replace table descriptor replacement) socket act trace effects)) ∧
    (∀ loader table socket dest payload env s timing trace,
      RuntimeEntry loader table socket (.send dest payload) s →
      Terminal loader env socket dest payload s timing trace timing.effects →
      Owns table socket ∧ timing.effects.retainsInputLoan = false ∧
        timing.effects.pendingCompletion = false ∧ timing.effects.eventPublished = false ∧
        timing.effects.shellResumes = false)

end Discv5.ShellSend.ARM64.MacOS
