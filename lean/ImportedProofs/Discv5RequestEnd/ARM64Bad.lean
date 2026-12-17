import ImportedProofs.Discv5RequestEnd.ARM64Count
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def recorded (base : Address) (q now : Address) (v : BitVec 8) (s : State) :=
  let u := setCountState base q (raised v) (counted base v s)
  timestampState base q now (clockState base now u)

def recordedTrace (base q work : Address) :=
  countTrace base q ++ (setCountTrace base q ++ (clockTrace base work ++ timestampTrace base q))

structure RecordAccess (initial s : State) (l : Layout) (i : Input) (n : Nat) : Prop where
  read : s.mem.canRead ((peerBase i n)+107) 1 = true
  write : s.mem.canWrite ((peerBase i n)+107) 1 = true
  clock : (setCountState initial.pc (peerBase i n) (raised (i.peers n).failures) (counted initial.pc (i.peers n).failures s)).mem.canRead (l.scratch.base+24) 8 = true
  stamp : (setCountState initial.pc (peerBase i n) (raised (i.peers n).failures) (counted initial.pc (i.peers n).failures s)).mem.canWrite ((peerBase i n)+128) 8 = true
  image : Guard initial (setCountState initial.pc (peerBase i n) (raised (i.peers n).failures) (counted initial.pc (i.peers n).failures s))

theorem record_run (o : Start l i book d code initial) (h : Located l code initial (peerBase i n) (sitePC initial.pc 25) s)
    (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
    (data : Routing l i s.mem)
    (byte : s.mem.read8 ((peerBase i n)+107) = (i.peers n).failures)
    (guard : Guard initial s)
    (access : RecordAccess initial s l i n) :
    let t := recorded initial.pc (peerBase i n) i.now (i.peers n).failures s
    Replay initial.pc (continuation initial) s (recordedTrace initial.pc (peerBase i n) l.scratch.base) t ∧
      Located l code initial (peerBase i n) (sitePC initial.pc 30) t ∧
      t.readReg64 (.gpr 9) = (raised (i.peers n).failures) ∧ Routing l i t.mem ∧
      Writes l s.mem t.mem (failed i n) := by
  have small := (peer_bound hit).1
  have count := o.node_cell (off := 107) (size := 1) baseAddr small (by decide) (by decide)
  have stamp := o.node_cell (off := 128) (size := 8) baseAddr small (by decide) (by decide)
  obtain ⟨a,ha,inc,m1⟩ := count_run o h byte guard access.read
  obtain ⟨b,hb,r1,w1⟩ := write_setCount o ha count guard inc access.write
  rw [m1] at w1
  have next := data.store (off := 107) baseAddr o.space small (by decide) (by decide)
    (by decide) (by decide) w1
  obtain ⟨c,hc,time,r2,m2⟩ := read_clock o hb next.clock access.image access.clock
  obtain ⟨d,hd,r3,w2⟩ := write_timestamp o hc stamp access.image time access.stamp
  rw [m2] at w2
  exact ⟨a.append (b.append (c.append d)),hd,r3.trans (r2.trans (r1.trans inc)),
    data.fail baseAddr o.space hit w1 w2⟩

end Discv5.RequestEnd.ARM64
