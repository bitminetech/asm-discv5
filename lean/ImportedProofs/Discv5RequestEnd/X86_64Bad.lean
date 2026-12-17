import ImportedProofs.Discv5RequestEnd.X86_64Count
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def recorded (base : Address) (q now : Address) (v : BitVec 8) (s : Cpu) :=
  let u := setCountState base q (raised v) (counted base v s)
  timestampState base q now (clockState base now u)

def recordedTrace (base q work : Address) :=
  countTrace base q ++ (setCountTrace base q ++ (clockTrace base work ++ timestampTrace base q))

theorem record_run (o : Start l i book d code initial) (h : Located l code initial (peerBase i n) (sitePC initial.rip 26) s)
    (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
    (data : Routing l i (byteView s.mem))
    (byte : (byteView s.mem).read8 ((peerBase i n)+107) = (i.peers n).failures)
    (guard : Guard initial s) :
    let t := recorded initial.rip (peerBase i n) i.now (i.peers n).failures s
    Replay initial.rip (continuation initial) s (recordedTrace initial.rip (peerBase i n) l.scratch.base) t ∧
      Located l code initial (peerBase i n) (sitePC initial.rip 31) t ∧
      t.regs.rax = (raised (i.peers n).failures) ∧ Routing l i (byteView t.mem) ∧
      Writes l (byteView s.mem) (byteView t.mem) (failed i n) := by
  have small := (peer_bound hit).1
  have count := o.node_cell (off := 107) (size := 1) baseAddr small (by decide) (by decide)
  have stamp := o.node_cell (off := 128) (size := 8) baseAddr small (by decide) (by decide)
  obtain ⟨a,ha,inc,m1⟩ := count_run o h byte guard
  obtain ⟨b,hb,r1,w1⟩ := write_setCount o ha count guard inc
  rw [m1] at w1
  have next := data.store (off := 107) baseAddr o.space small (by decide) (by decide)
    (by decide) (by decide) w1
  obtain ⟨c,hc,time,r2,m2⟩ := read_clock o hb next.clock trivial
  obtain ⟨d,hd,r3,w2⟩ := write_timestamp o hc stamp trivial time
  rw [m2] at w2
  exact ⟨a.append (b.append (c.append d)),hd,r3.trans (r2.trans (r1.trans inc)),
    data.fail baseAddr o.space hit w1 w2⟩

end Discv5.RequestEnd.X86_64
