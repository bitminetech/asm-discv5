import ImportedProofs.Discv5RequestEnd.RISCV64Count
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def recorded (p : Placement) (base : Address) (q now : Address) (v : BitVec 8) (s : Machine) :=
  let u := setCountState p base q (raised v) (counted base v s)
  timestampState p base q now (clockState base now u)

def recordedTrace (base q work : Address) :=
  countTrace base q ++ (setCountTrace base q ++ (clockTrace base work ++ timestampTrace base q))

structure RecordAccess (p : Placement) (base : Address) (initial s : Machine) (l : Layout) (i : Input) (n : Nat) : Prop where
  read : ByteRead p (put s .nextPC (fallPC base 32)) ((peerBase i n)+107)
  count : Guard p base initial (counted base (i.peers n).failures s)
  write : ENREndpoint.RISCV64.OrdinaryWrite (put (counted base (i.peers n).failures s) .nextPC (fallPC base 34)) ((peerBase i n)+107) (p.physical ((peerBase i n)+107)) 1
  image : Guard p base initial (setCountState p base (peerBase i n) (raised (i.peers n).failures) (counted base (i.peers n).failures s))
  clock : WordRead p (put (setCountState p base (peerBase i n) (raised (i.peers n).failures) (counted base (i.peers n).failures s)) .nextPC (fallPC base 35)) (l.scratch.base+24)
  time : Guard p base initial (clockState base i.now (setCountState p base (peerBase i n) (raised (i.peers n).failures) (counted base (i.peers n).failures s)))
  stamp : Bucket.RISCV64.OrdinaryWordWrite (put (clockState base i.now (setCountState p base (peerBase i n) (raised (i.peers n).failures) (counted base (i.peers n).failures s))) .nextPC (fallPC base 36)) ((peerBase i n)+128) (p.physical ((peerBase i n)+128))

theorem record_run (o : Start p base l i book d code initial) (h : Located p base l code initial (peerBase i n) (sitePC base 32) s)
    (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
    (data : Routing l i (ramView p s))
    (byte : (ramView p s).read8 ((peerBase i n)+107) = (i.peers n).failures)
    (guard : Guard p base initial s)
    (access : RecordAccess p base initial s l i n) :
    let t := recorded p base (peerBase i n) i.now (i.peers n).failures s
    BodyReplay base (link initial) s (recordedTrace base (peerBase i n) l.scratch.base) t ∧
      Located p base l code initial (peerBase i n) (sitePC base 37) t ∧
      t.regs.get? .x5 = some (raised (i.peers n).failures) ∧ Routing l i (ramView p t) ∧
      Writes l (ramView p s) (ramView p t) (failed i n) := by
  have small := (peer_bound hit).1
  have count := o.node_cell (off := 107) (size := 1) baseAddr small (by decide) (by decide)
  have stamp := o.node_cell (off := 128) (size := 8) baseAddr small (by decide) (by decide)
  obtain ⟨a,ha,inc,m1⟩ := count_run o h byte guard access.read
  obtain ⟨b,hb,r1,w1⟩ := write_setCount o ha count access.count inc access.write
  rw [m1] at w1
  have next := data.store (off := 107) baseAddr o.space small (by decide) (by decide)
    (by decide) (by decide) w1
  obtain ⟨c,hc,time,r2,m2⟩ := read_clock o hb next.clock access.image access.clock
  obtain ⟨d,hd,r3,w2⟩ := write_timestamp o hc stamp access.time time access.stamp (o.aligned_stamp baseAddr small)
  rw [m2] at w2
  exact ⟨a.append (b.append (c.append d)),hd,r3.trans (r2.trans (r1.trans inc)),
    data.fail baseAddr o.space hit w1 w2⟩

end Discv5.RequestEnd.RISCV64
