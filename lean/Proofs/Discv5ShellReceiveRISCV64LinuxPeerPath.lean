import Proofs.Discv5ShellReceiveRISCV64LinuxPublicBase

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link ClockCompletion userEnvCall)

local notation "ClockReplay" => Discv5.ShellNow.LinuxRISCV64.Replay
local notation "ClockComplete" => Discv5.ShellNow.LinuxRISCV64.finished
local notation "ClockEntry" => Discv5.ShellNow.LinuxRISCV64.Entry
local notation "EndpointReplay" => Discv5.ShellEndpoint.LinuxRISCV64.Replay
local notation "EndpointComplete" => Discv5.ShellEndpoint.LinuxRISCV64.Completed
local notation "EndpointEntry" => Discv5.ShellEndpoint.LinuxRISCV64.Entry

theorem Replay.append {place : Placement} {initial s t u : Machine}
    {first second : List Observation} {pre post : List Effect}
    (a : Replay place initial s first pre t)
    (b : Replay place initial t second post u) :
    Replay place initial s (first ++ second) (pre ++ post) u := by
  induction a with
  | done => exact b
  | ordinary site actual notTrap granted step _ ih =>
    exact .ordinary site actual notTrap granted step (ih b)
  | clock c childPlace linked start live returnPC stack checked child _ ih =>
    simpa only [List.append_assoc] using
      Replay.clock c childPlace linked start live returnPC stack checked child (ih b)
  | endpoint childPlace linked start live returnPC checked source target child _ ih =>
    simpa only [List.append_assoc] using
      Replay.endpoint childPlace linked start live returnPC checked source target child (ih b)
  | poll site actual offset isTrap grant call trap c _ ih =>
    exact .poll site actual offset isTrap grant call trap c (ih b)
  | receive site actual offset isTrap grant call flags trap c _ ih =>
    exact .receive site actual offset isTrap grant call flags trap c (ih b)

def PeerEdge (place : Placement) (owner s t : Machine)
    (trace : List Observation) (effects : List Effect) : Prop :=
  ∀ a b, Peer place owner a →
    Replay place (patch owner a b) (patch s a b) trace effects (patch t a b)

def ClockPeerEdge (place : Placement) (owner s t : Machine) (c : ClockCompletion)
    (trace : List Discv5.ShellNow.LinuxRISCV64.Observation) : Prop :=
  ∀ a b, Peer place owner a →
    ClockEntry (clockPlacement place (patch s a b)) (patch s a b) ∧
    ClockComplete (clockPlacement place (patch s a b)) c (patch s a b) (patch t a b) trace ∧
    ∀ mid pre post, ClockReplay (clockPlacement place s) c (pc s) (sp s) (link s) s pre mid →
      ClockReplay (clockPlacement place s) c (pc s) (sp s) (link s) mid post t → trace = pre ++ post →
      ClockReplay (clockPlacement place (patch s a b)) c (pc s) (sp s) (link s) (patch s a b) pre (patch mid a b) ∧
      ClockReplay (clockPlacement place (patch s a b)) c (pc s) (sp s) (link s) (patch mid a b) post (patch t a b)

def EndpointPeerEdge (place : Placement) (owner s t : Machine)
    (trace : List Discv5.ShellEndpoint.LinuxRISCV64.Observation) : Prop :=
  ∀ a b, Peer place owner a →
    EndpointEntry (endpointPlacement place (patch s a b)) (patch s a b) ∧
    EndpointComplete (patch s a b) (patch t a b) trace ∧
    ∀ mid pre post, EndpointReplay (pc s) (link s) s pre mid →
      EndpointReplay (pc s) (link s) mid post t → trace = pre ++ post →
      EndpointReplay (pc s) (link s) (patch s a b) pre (patch mid a b) ∧
      EndpointReplay (pc s) (link s) (patch mid a b) post (patch t a b)

inductive PeerPath (place : Placement) (owner : Machine) :
    {s : Machine} → {trace : List Observation} → {effects : List Effect} → {t : Machine} →
      Replay place owner s trace effects t → Prop
  | done (s : Machine) : PeerPath place owner (Replay.done s)
  | ordinary {s t final trace effects} {i : Site} {actual : currentAt owner s i}
      {notTrap : i.instr ≠ .ECALL ()} {grant : userLoan place owner s i}
      {retired : (retire i.encoding.width i.instr).run s = .ok true t}
      {later : Replay place owner t trace effects final}
      (paired : PeerEdge place owner s t
        [.user (pc s) (granulesAt (pc s) i.encoding) (accesses i.scalar s).1 (accesses i.scalar s).2
          (operands i.scalar s)] [])
      (observable : PublicEdge place owner s t
        [.user (pc s) (granulesAt (pc s) i.encoding) (accesses i.scalar s).1 (accesses i.scalar s).2
          (operands i.scalar s)] [])
      (rest : PeerPath place owner later) :
    PeerPath place owner (Replay.ordinary i actual notTrap grant retired later)
  | clock {s t final trace effects calls} {c : ClockCompletion} {start : pc s = clockBase (pc owner)}
      {active : pc s ≠ link owner} {returns : clockLink owner s} {stack : sp s = sp owner - 224}
      {checked : ClockEntry (clockPlacement place s) s}
      {child : ClockComplete (clockPlacement place s) c s t calls}
      {later : Replay place owner t trace effects final}
      (paired : ClockPeerEdge place owner s t c calls)
      (observable : PublicEdge place owner s t (calls.map .clock) [.clock c]) (rest : PeerPath place owner later) :
    PeerPath place owner (Replay.clock c (clockPlacement place s) rfl start active returns stack checked child later)
  | endpoint {s t final trace effects calls} {start : pc s = endpointBase (pc owner)}
      {active : pc s ≠ link owner}
      {returns : link s = pc owner + BitVec.ofNat 64 (endpointCall + 4)}
      {checked : EndpointEntry (endpointPlacement place s) s}
      {source : readLoan place owner (readGPR s (r 10)) 24}
      {target : writeLoan place owner (readGPR s (r 11)) 32}
      {child : EndpointComplete s t calls}
      {later : Replay place owner t trace effects final}
      (paired : EndpointPeerEdge place owner s t calls)
      (observable : PublicEdge place owner s t (calls.map .endpoint) []) (rest : PeerPath place owner later) :
    PeerPath place owner (Replay.endpoint (endpointPlacement place s) rfl start active returns checked source target child later)
  | poll {s trapped final trace effects} {i : Site} {actual : currentAt owner s i}
      {site : i.offset = pollOffset} {isTrap : i.instr = .ECALL ()}
      {grant : pollLoan place owner (pollCall place s)} {number : (pollCall place s).number = 73}
      {trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (pc s)) trapped}
      {c : PollCompletion}
      {later : Replay place owner (complete trapped (pc s + 4) (rawPoll c) (pollMemory place s c)) trace effects final}
      (paired : PeerEdge place owner s (complete trapped (pc s + 4) (rawPoll c) (pollMemory place s c))
        [.poll (pc s) (granulesAt (pc s) i.encoding) (pollCall place s)] [.poll (pollCall place s) c])
      (observable : PublicEdge place owner s (complete trapped (pc s + 4) (rawPoll c) (pollMemory place s c))
        [.poll (pc s) (granulesAt (pc s) i.encoding) (pollCall place s)] [.poll (pollCall place s) c])
      (rest : PeerPath place owner later) :
    PeerPath place owner (Replay.poll i actual site isTrap grant number trap c later)
  | receive {s trapped final trace effects} {i : Site} {actual : currentAt owner s i}
      {site : i.offset = receiveOffset} {isTrap : i.instr = .ECALL ()}
      {grant : receiveLoan place owner (receiveCall place s)} {number : (receiveCall place s).number = 207}
      {flags : (receiveCall place s).flags = 64}
      {trap : (prepare 4 (.ECALL ())).run s = .ok (userEnvCall (pc s)) trapped}
      {c : ReceiveCompletion}
      {later : Replay place owner (complete trapped (pc s + 4) (rawReceive c) (receiveMemory place s c)) trace effects final}
      (paired : PeerEdge place owner s (complete trapped (pc s + 4) (rawReceive c) (receiveMemory place s c))
        [.receive (pc s) (granulesAt (pc s) i.encoding) (receiveCall place s)] [.receive (receiveCall place s) c])
      (observable : PublicEdge place owner s (complete trapped (pc s + 4) (rawReceive c) (receiveMemory place s c))
        [.receive (pc s) (granulesAt (pc s) i.encoding) (receiveCall place s)] [.receive (receiveCall place s) c])
      (rest : PeerPath place owner later) :
    PeerPath place owner (Replay.receive i actual site isTrap grant number flags trap c later)

theorem PeerPath.append {place : Placement} {owner s t u : Machine}
    {pre post : List Observation} {used rest : List Effect}
    {left : Replay place owner s pre used t} {right : Replay place owner t post rest u}
    (prefixPath : PeerPath place owner left) (suffixPath : PeerPath place owner right) :
    PeerPath place owner (left.append right) := by
  induction prefixPath with
  | done => exact suffixPath
  | @ordinary s t final trace effects i actual notTrap grant retired later paired observable _ ih =>
    exact .ordinary (actual := actual) (notTrap := notTrap) (grant := grant) (retired := retired) paired observable (ih suffixPath)
  | @clock s t final trace effects calls c start live returns stack checked child later paired observable _ ih =>
    simpa only [List.append_assoc] using PeerPath.clock (start := start) (active := live)
      (returns := returns) (stack := stack) (checked := checked) (child := child) paired observable (ih suffixPath)
  | @endpoint s t final trace effects calls start live returns checked source target child later paired observable _ ih =>
    simpa only [List.append_assoc] using PeerPath.endpoint (start := start) (active := live)
      (returns := returns) (checked := checked) (source := source) (target := target) (child := child) paired observable (ih suffixPath)
  | @poll s trapped final trace effects i actual site isTrap grant number trap c later paired observable _ ih =>
    exact .poll (actual := actual) (site := site) (isTrap := isTrap) (grant := grant) (number := number)
      (trap := trap) paired observable (ih suffixPath)
  | @receive s trapped final trace effects i actual site isTrap grant number flags trap c later paired observable _ ih =>
    exact .receive (actual := actual) (site := site) (isTrap := isTrap) (grant := grant) (number := number)
      (flags := flags) (trap := trap) paired observable (ih suffixPath)

theorem PeerPath.transport {place : Placement} {owner s t : Machine}
    {trace : List Observation} {effects : List Effect} {run : Replay place owner s trace effects t}
    (proof : PeerPath place owner run) (a : Address) (b : BitVec 8) (peer : Peer place owner a) :
    Replay place (patch owner a b) (patch s a b) trace effects (patch t a b) := by
  induction proof with
  | done => exact .done _
  | ordinary paired _ _ ih => exact (paired a b peer).append ih
  | @clock s t final trace effects calls c start live returns stack checked child later paired _ _ ih =>
    obtain ⟨entry, done, _⟩ := paired a b peer
    exact .clock c _ rfl start live returns stack entry done ih
  | @endpoint s t final trace effects calls start live returns checked source target child later paired _ _ ih =>
    obtain ⟨entry, done, _⟩ := paired a b peer
    have src : readLoan place (patch owner a b) (readGPR (patch s a b) (r 10)) 24 :=
      (readGPRPatch s a b (r 10)).symm ▸ source
    have dst : writeLoan place (patch owner a b) (readGPR (patch s a b) (r 11)) 32 :=
      (readGPRPatch s a b (r 11)).symm ▸ target
    exact .endpoint _ rfl start live returns entry src dst done ih
  | poll paired _ _ ih => exact (paired a b peer).append ih
  | receive paired _ _ ih => exact (paired a b peer).append ih

theorem PeerPath.expose {place : Placement} {owner s t : Machine}
    {trace : List Observation} {effects : List Effect} {run : Replay place owner s trace effects t}
    (proof : PeerPath place owner run) (ram : RAM)
    (original : SameRAM (EventBacking place owner) owner.mem ram) :
    ∀ (live : RAM) (other : List NativeInput),
      SameRAM (EventBacking place owner) s.mem live → PublicInputs (effects.map Effect.input) other →
      ∃ final actual, Replay place {owner with mem := ram} {s with mem := live} trace actual final ∧
        actual.map Effect.input = other ∧ PublicView (EventBacking place owner) t final := by
  induction proof with
  | done =>
    intro live other current transcript
    cases transcript
    exact ⟨_, [], .done _, rfl, rfl, current⟩
  | ordinary _ obs _ ih | endpoint _ obs _ ih =>
    intro live other current transcript
    obtain ⟨mid, first, ran, eq, paired⟩ := obs ram live [] original current .done
    obtain ⟨final, later, tail, done, exposed⟩ := ih mid.mem other paired.2 transcript
    rw [paired.replace] at tail
    refine ⟨final, first ++ later, ?_, by rw [List.map_append, eq, done, List.nil_append], exposed⟩
    simpa only [List.singleton_append] using ran.append tail
  | @clock s t final trace effects calls completion start active returns stack checked child later _ obs _ ih =>
    intro live other current transcript
    cases transcript with
    | clock c rest =>
      obtain ⟨mid, first, ran, eq, paired⟩ := obs ram live [.clock completion] original current (.clock completion .done)
      obtain ⟨final, later, tail, done, exposed⟩ := ih mid.mem _ paired.2 rest
      rw [paired.replace] at tail
      exact ⟨final, first ++ later, ran.append tail, by rw [List.map_append, eq, done]; rfl, exposed⟩
  | @poll s trapped final trace effects i actual site isTrap grant number trap completion later _ obs _ ih =>
    intro live other current transcript
    cases transcript with
    | poll c rest =>
      obtain ⟨mid, first, ran, eq, paired⟩ := obs ram live [.poll completion] original current (.poll completion .done)
      obtain ⟨final, later, tail, done, exposed⟩ := ih mid.mem _ paired.2 rest
      rw [paired.replace] at tail
      refine ⟨final, first ++ later, ?_, by rw [List.map_append, eq, done]; rfl, exposed⟩
      exact ran.append tail
  | receive _ obs _ ih =>
    intro live other current transcript
    cases transcript with
    | @receive xs ys c d same rest =>
      obtain ⟨mid, first, ran, eq, paired⟩ := obs ram live [.receive d] original current (.receive same .done)
      obtain ⟨final, later, tail, done, exposed⟩ := ih mid.mem _ paired.2 rest
      rw [paired.replace] at tail
      exact ⟨final, first ++ later, ran.append tail, by rw [List.map_append, eq, done]; rfl, exposed⟩

end Discv5.ShellReceive.RISCV64.Linux
