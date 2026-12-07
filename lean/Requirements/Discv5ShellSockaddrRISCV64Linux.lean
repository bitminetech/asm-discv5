import Models.Discv5ShellSockaddrRISCV64LinuxFlow
import Reference.Discv5ShellSockaddr

namespace Discv5.ShellSockaddr.RISCV64.Linux

open LeanRV64D

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

/-- Linux RV64GC calling boundary with compressed instructions enabled,
Zicfilp inactive, an aligned stack, and live ordinary RAM leases. The
physical backing and peer condition exclude aliases into live code,
input, output or OS translation metadata. -/
structure Entry (place : Placement) (s : Machine) : Prop where
  boundary : LinuxBoundary place (pc s) (source s) (destination s) s
  image : ∀ i < imageBytes.length,
    place.mapping.byteAt (pc s + BitVec.ofNat 64 i) = imageBytes[i]!
  width : (code (pc s)).Valid
  alignment : (pc s).toNat % 4 = 0
  inputExtent : (input (source s)).Valid
  outputExtent : (output (destination s)).Valid
  inputAlignment : (source s).toNat % 8 = 0
  outputAlignment : (destination s).toNat % 8 = 0
  sp : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  initialPC : s.regs.get? .PC = some (pc s)
  fullRegs : ∃ rf, agrees s rf
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬(code (pc s)).Contains (link s)
  returnExecutable : place.mapping.executable (link s)

def Completed (s t : Machine) (events : List Observation) : Prop :=
  Replay (pc s) (link s) s events t ∧ t.regs.get? .PC = some (link s)

def Granted (place : Placement) (s : Machine) (event : Observation) : Prop :=
  (∀ f ∈ event.fetches, ∀ i < f.2,
    (code (pc s)).Contains (f.1 + BitVec.ofNat 64 i) ∧
      place.mapping.executable (f.1 + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.read = some (a, w) → (w = 4 ∨ w = 8) ∧ a.toNat % w = 0 ∧
    ∀ i < w, (input (source s)).Contains (a + BitVec.ofNat 64 i) ∧
      place.mapping.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.write = some (a, w) → (w = 2 ∨ w = 4 ∨ w = 8) ∧ a.toNat % w = 0 ∧
    ∀ i < w, (output (destination s)).Contains (a + BitVec.ofNat 64 i) ∧
      place.writable (a + BitVec.ofNat 64 i))

def Peer (place : Placement) (s : Machine) (a : Address) : Prop :=
  place.ordinary a ∧
  (∀ v, leased (source s) (pc s) v → place.backing v ≠ a) ∧
  ¬Owned place (destination s) a

def patch (s : Machine) (a : Address) (b : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat b}

structure PublicEq (a b : Machine) (left right : Placement) : Prop where
  pc : pc a = pc b
  link : link a = link b
  inputAddress : source a = source b
  outputAddress : destination a = destination b
  family : socketFamily a = socketFamily b
  tag : (fields left.mapping (source a)).family = (fields right.mapping (source b)).family

def outputView (place : Placement) (s : Machine) : LinuxMapping :=
  {place.mapping with byteAt := fun v => s.mem[(place.backing v).toNat]?.getD 0}

def Encoded (place : Placement) (s : Machine) : UDPEndpoint → Prop
  | .ipv4 e p =>
      e.udp = some p ∧ (fields place.mapping (source s)).family = 4#64 ∧
      (fields place.mapping (source s)).port.truncate 16 = p.toBitVec ∧
      ∀ i : Fin 4, place.mapping.byteAt (source s + BitVec.ofNat 64 (16 + i.val)) = e.ip[i].toBitVec
  | .ipv6 e p =>
      e.udp = some p ∧ (fields place.mapping (source s)).family = 6#64 ∧
      (fields place.mapping (source s)).port.truncate 16 = p.toBitVec ∧
      ∀ i : Fin 16, place.mapping.byteAt (source s + BitVec.ofNat 64 (16 + i.val)) = e.ip[i].toBitVec

/-- A native tag outside IPv4 and IPv6 is rejected. The IPv6-socket
header is written before this tag check. Other rejected sockets stay zero. -/
def rejectedLayout (family port : Address) (i : Nat) : UInt8 :=
  if family = 6#64 then
    if i < 2 then (header .linux true)[i]!
    else if i < 4 then networkPort (UInt16.ofBitVec (port.truncate 16)) (i - 2)
    else 0
  else 0

def Encodes (place : Placement) (s t : Machine) (e : UDPEndpoint) : Prop :=
  let payload := sockaddr .linux (UInt64.ofNat (socketFamily s).toNat) e
  t.regs.get? .x10 = some (BitVec.ofNat 64 payload.length) ∧
    ∀ i < 32, (outputView place t).byteAt (destination s + BitVec.ofNat 64 i) = (payload.byte i).toBitVec

/-- Costs in a fixed public latency context depend on the executed integer
instruction and its ordinary-RAM access addresses and widths. Input bytes
may vary while those costs agree. The caller retains volatile registers
privately and publishes the status and emitted fields. -/
def time (cost : Observation → Nat) (events : List Observation) : Nat := (events.map cost).sum

def requirements : Requirements where
  image := Discv5.ShellSockaddr.RISCV64.Linux.image
  reference := ∀ place s t events, Entry place s → Completed s t events →
    let f := fields place.mapping (source s)
    (∀ e, Encoded place s e → Encodes place s t e) ∧
    (f.family ≠ 4#64 → f.family ≠ 6#64 →
      t.regs.get? .x10 = some 0#64 ∧
      ∀ i < 32, (outputView place t).byteAt (destination s + BitVec.ofNat 64 i) =
        (rejectedLayout (socketFamily s) f.port i).toBitVec)
  abi := ∀ place s t events, Entry place s → Completed s t events →
    Kept s t ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ place s t events, Entry place s → Completed s t events →
    (∀ event ∈ events, Granted place s event) ∧
    ∀ a, ¬Owned place (destination s) a → t.mem[a.toNat]? = s.mem[a.toNat]?
  termination := ∀ place s, Entry place s → ∃ t events, Completed s t events ∧ events.length ≤ 33 ∧
    (∀ other trace, Completed s other trace → other = t ∧ trace = events) ∧
    ∀ mid steps, Replay (pc s) (link s) s steps mid → steps.length ≤ 33
  concurrency := ∀ place s t events, Entry place s → Completed s t events →
    ∀ a b, Peer place s a → ∀ mid before after,
      Replay (pc s) (link s) s before mid →
      Replay (pc s) (link s) mid after t → events = before ++ after →
      Replay (pc s) (link s) (patch mid a b) after (patch t a b)
  publicTrace := ∀ left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.regs.get? .PC = bf.regs.get? .PC
  disclosure := ∀ left right a b af bf ta tb e f, Entry left a → Entry right b → PublicEq a b left right →
    Encoded left a e → Encoded right b f →
    (sockaddr .linux (UInt64.ofNat (socketFamily a).toNat) e).bytes =
      (sockaddr .linux (UInt64.ofNat (socketFamily b).toNat) f).bytes →
    Completed a af ta → Completed b bf tb → af.regs.get? .x10 = bf.regs.get? .x10 ∧
      ∀ i < 32, (outputView left af).byteAt (destination a + BitVec.ofNat 64 i) =
        (outputView right bf).byteAt (destination b + BitVec.ofNat 64 i)
  timing := ∀ cost left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ place s t events, Entry place s → Completed s t events →
    Kept s t ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ ∀ event ∈ events, Granted place s event

end Discv5.ShellSockaddr.RISCV64.Linux
