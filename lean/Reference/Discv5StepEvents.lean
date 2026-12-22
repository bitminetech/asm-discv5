import Reference.Discv5OwnedKey
import Reference.Discv5OnDatagram

namespace Discv5.Step

abbrev Word := BitVec 64
abbrev Stream := Nat → BitVec 8

/-- Index zero is the first byte after the ByteList's offset. -/
def word (b : Stream) (p : Nat) : Word :=
  b (p+7) ++ b (p+6) ++ b (p+5) ++ b (p+4) ++ b (p+3) ++ b (p+2) ++ b (p+1) ++ b p

def bytes (b : Stream) (p n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun j => UInt8.ofBitVec (b (p + j.val))

structure Event where
  start : Nat
  size : Nat
  kind : Nat
  deriving DecidableEq, Repr

def event (b : Stream) (p : Nat) : Event :=
  ⟨p,(word b p).toNat,(word b (p+8)).toNat⟩

def endpoint (b : Stream) (p : Nat) : OnDatagram.Endpoint :=
  ⟨word b (p+16),word b (p+24),bytes b (p+32) 16⟩

def datagram (b : Stream) (p : Nat) (node : EthLibPacket.Networking.Discv5.NodeId) :
    OnDatagram.Input :=
  ⟨node,endpoint b p,⟨(bytes b (p+56) (word b (p+48)).toNat).toArray⟩⟩

def family (b : Stream) (p : Nat) : Bool :=
  word b (p+24) == 4 || word b (p+24) == 6

def key (b : Stream) (p : Nat) : Stream := fun k => b (p+24+k)

def body (b : Stream) (p n kind : Nat) : Bool :=
  match kind with
  | 1 => 56 ≤ n && (word b (p+48)).toNat ≤ 1280 &&
      (word b (p+48)).toNat ≤ n-56 && family b p
  | 2 => 24 ≤ n && (word b (p+16)).toNat ≤ n-24
  | 3 => 48 ≤ n
  | 4 => 48 ≤ n && family b p && (word b (p+16)).toNat < 65536
  | 5 =>
    let len := (word b (p+16)).toNat
    let value := (word b (p+40)).toNat
    48 ≤ n && 1 ≤ len && len ≤ 16 && value ≤ 64 && value ≤ n-48 &&
      OwnedKey.reference (key b p) len == 0
  | 6 => 56 ≤ n
  | 7 | 8 => 24 ≤ n
  | _ => false

/-- Check the complete event list before returning any work to the commit
    phase. The count in the ByteList measures bytes, including padding. -/
def scan (b : Stream) (p remaining : Nat) : Option (List Event) :=
  if remaining = 0 then some []
  else if remaining < 16 then none
  else
    let e := event b p
    if _h : 16 ≤ e.size ∧ e.size % 8 = 0 ∧ e.size ≤ remaining then
      if body b p e.size e.kind then
        (scan b (p+e.size) (remaining-e.size)).map (e :: ·)
      else none
    else none
termination_by remaining
decreasing_by
  have positive : 0 < (event b p).size := Nat.lt_of_lt_of_le (by decide : 0 < 16) _h.1
  exact Nat.sub_lt (by omega) positive

def room (events : Nat) : Nat := 24 + 32768 + 16384 * events

inductive Verdict where
  | short
  | invalid
  | ready (events : List Event)
  deriving DecidableEq, Repr

def Verdict.status : Verdict → Word
  | .short => 1
  | .invalid => 3
  | .ready _ => 0

def preflight (scratch : Nat) (b : Stream) (count actions : Nat) : Verdict :=
  if scratch < 65536 then .short
  else match scan b 0 count with
    | none => .invalid
    | some es => if actions < room es.length then .short else .ready es

end Discv5.Step
