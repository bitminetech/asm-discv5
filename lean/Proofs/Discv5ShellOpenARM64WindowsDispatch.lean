import Proofs.Discv5ShellOpenARM64WindowsThunk

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {owner s : State} {c : Environment} {old : Option UInt32}

inductive Site where
  | startup | socket | setOption | ioctl | bind | name | setupError | close | socketError | cleanup

def Site.operation : Site → Operation
  | .startup => .startup
  | .socket => .socket
  | .setOption => .setOption
  | .ioctl => .ioctl
  | .bind => .bind
  | .name => .name
  | .setupError => .lastError
  | .close => .close
  | .socketError => .lastError
  | .cleanup => .cleanup

def Site.index : Site → Slot
  | .startup => 29
  | .socket => 46
  | .setOption => 59
  | .ioctl => 67
  | .bind => 76
  | .name => 83
  | .setupError => 90
  | .close => 93
  | .socketError => 99
  | .cleanup => 101

def Site.next : Site → Slot
  | .startup => 30
  | .socket => 47
  | .setOption => 60
  | .ioctl => 68
  | .bind => 77
  | .name => 84
  | .setupError => 91
  | .close => 94
  | .socketError => 100
  | .cleanup => 102

def Site.delta : Site → Address
  | .startup => 0xd94
  | .socket => 0xd5c
  | .setOption => 0xd34
  | .ioctl => 0xd20
  | .bind => 0xd08
  | .name => 0xcf8
  | .setupError => 0xce8
  | .close => 0xce8
  | .socketError => 0xcc4
  | .cleanup => 0xcd4

theorem Site.branch (site : Site) : decoded site.index = some (.bl site.delta) := by
  cases site <;> decide +kernel

theorem Site.address (site : Site) (base : Address) :
    pcAt base site.index + site.delta = stub site.operation base ∧
    pcAt base site.index + 4 = pcAt base site.next := by
  cases site <;> constructor <;> simp only [pcAt, BitVec.add_assoc] <;> rfl

def Site.enter (site : Site) (owner s : State) : State :=
  (s.writeReg64 .lr (pcAt owner.pc site.next)).setPC (stub site.operation owner.pc)

def Site.atAPI (site : Site) (owner s : State) : State :=
  apiState site.operation owner (site.enter owner s)

theorem Site.linked (site : Site) : Linked owner (site.atAPI owner s) site.operation := by
  cases site <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩

theorem dispatch (e : Entry ep owner) (fr : Frame owner s) (site : Site)
    (pc : s.pc = pcAt owner.pc site.index) (live : s.status = .Running) :
    ∃ trace, Directed owner c s trace [] (site.atAPI owner s) old old ∧ trace.length = 4 := by
  have step : (userProgram owner.pc).evalInst (.bl site.delta) s = site.enter owner s := by
    change ((s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + site.delta)) = _
    rw [pc, (site.address _).1, (site.address _).2]
    rfl
  have progress : (site.enter owner s).pc =
      targetPC (layout owner) c.replies site.index s.pc (.bl site.delta) := by
    change stub site.operation owner.pc = s.pc + site.delta
    rw [pc, (site.address _).1]
  have entered : Frame owner (site.enter owner s) := frame_same_memory rfl fr
  obtain ⟨trace, run, len⟩ := thunk (old := old) (c := c) e entered site.operation rfl live
  exact ⟨_, .ordinary site.index _ (fetches e fr pc live site.branch) (caller_live e pc)
    (by intro h; cases h) trivial trivial progress step run, by rw [List.length_cons, len]⟩

def Site.finish (site : Site) (owner s : State) (c : Environment) (old : Option UInt32) : State :=
  resume c site.operation old (site.atAPI owner s)

theorem Site.arguments (site : Site) (owner s : State) :
    arguments (site.atAPI owner s) site.operation = arguments s site.operation := by
  cases site <;> rfl

theorem Site.loan (site : Site) (loan : NativeLoan owner s site.operation) :
    NativeLoan owner (site.atAPI owner s) site.operation := by
  cases site <;> exact loan

theorem invoke (e : Entry ep owner) (fr : Frame owner s) (site : Site)
    (pc : s.pc = pcAt owner.pc site.index) (live : s.status = .Running)
    (stack : s.sp = localBase owner) (loan : NativeLoan owner s site.operation)
    (licensed : site.operation = .lastError ↔ old.isSome = true) :
    ∃ trace, Directed owner c s trace
      [observed c.toExchange old site.operation (arguments s site.operation)]
      (site.finish owner s c old) old (pending c.replies site.operation) ∧ trace.length = 5 := by
  obtain ⟨trace, run, len⟩ := dispatch (old := old) (c := c) e fr site pc live
  have active : (site.atAPI owner s).pc ≠ continuation owner := (e.targets site.operation).2.2.1
  have issued : Directed owner c (site.atAPI owner s)
      [.native (api owner site.operation) (arguments (site.atAPI owner s) site.operation)]
      [observed c.toExchange old site.operation (arguments (site.atAPI owner s) site.operation)]
      (site.finish owner s c old) old (pending c.replies site.operation) :=
    .native site.operation live rfl active site.linked stack (site.loan loan) licensed (.done _)
  rw [site.arguments] at issued
  exact ⟨_, run.append issued, by rw [List.length_append, len]; rfl⟩

end Discv5.ShellOpen.ARM64.Windows
