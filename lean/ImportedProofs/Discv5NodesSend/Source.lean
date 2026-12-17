import ImportedProofs.Discv5NodesSend.Keep

namespace Discv5.NodesSend
open SendMessage (Layout Input Word Within offset_within)
open Crypto.Baseline (Address Region)
open Copy.ARM64 (readBytes readBytes_length)
open PacketEncode (SameBytes)
open Arm64 (Memory)

def Request.stop (r : Request) := r.start + r.records.length
def Request.lo (r : Request) := BitVec.ofNat 64 r.start
def Request.hi (r : Request) := BitVec.ofNat 64 r.stop
def selectorAt (l : Layout) (j : Nat) :=
  l.scratch.base + 13408#64 + (BitVec.ofNat 64 j <<< 3)

def Record.base (rec : Record) (l : Layout) :=
  if rec.selector = 0#64 then l.state else rec.selector

def Record.ptr (rec : Record) (l : Layout) :=
  rec.base l + (if rec.selector = 0#64 then 192#64 else 144#64)

def Record.lenAddr (rec : Record) (l : Layout) :=
  rec.base l + (if rec.selector = 0#64 then 184#64 else 136#64)

def Record.size (rec : Record) := BitVec.ofNat 64 rec.bytes.length

structure Borrow (l : Layout) (m : Memory) (rec : Record) : Prop where
  slot : rec.selector ≠ 0#64 → Within ⟨rec.selector,448⟩ l.stateArea
  length : m.read64 (rec.lenAddr l) = rec.size
  data : readBytes m (rec.ptr l) rec.bytes.length = rec.bytes

structure Source (m : Memory) (l : Layout) (r : Request) : Prop where
  range : r.stop ≤ 16
  selected : ∀ j (h : j < r.records.length),
    m.read64 (selectorAt l (r.start+j)) = r.records[j].selector
  records : ∀ rec ∈ r.records, Borrow l m rec

end Discv5.NodesSend
