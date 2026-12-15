import ImportedProofs.Discv5ENRDecode.RISCV64.MoveRun
import ImportedProofs.Discv5ENRDecode.RISCV64.PortEntry

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}


inductive Segment
  | parent (plan : Plan)
  | load (src : Addr) (n : Nat)
  | move (src dst : Addr) (n : Nat)

def Segment.steps : Segment → Nat
  | .parent plan => plan.steps
  | .load _ n => 7 * n + 4
  | .move _ _ n => 7 * n + 2

def ticks (script : List Segment) := (script.map Segment.steps).sum

theorem ticks_append (a b : List Segment) : ticks (a ++ b) = ticks a + ticks b := by
  simp [ticks]

theorem split_ticks {α : Type} (xs : List α) (n k : Nat) (h : xs.length = n + k) :
    ∃ a b, xs = a ++ b ∧ a.length = n ∧ b.length = k := by
  exact ⟨xs.take n, xs.drop n, (List.take_append_drop _ _).symm, by simp [h],
    by rw [List.length_drop, h]; omega⟩

inductive ScanRun (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage) :
    RegisterMachine → List (Option (PeerWrite layout ram)) → List Segment → RegisterMachine → Prop
  | idle {m} : ScanRun layout ram linked m [] [] m
  | parent {m peers p out} (time : peers.length = p.steps)
      (run : NativeLocal layout ram linked m peers p.obs out) :
      ScanRun layout ram linked m peers [.parent p] out
  | load {m peers u n out} (time : peers.length = 7 * n + 4)
      (view : VirtualState layout m u) (run : LoadRun layout ram linked m u n peers out) :
      ScanRun layout ram linked m peers [.load (u.reg 10) n] out
  | move {m peers src dst n out} (time : peers.length = 7 * n + 2)
      (run : MoveRun layout ram linked src dst n m peers out) :
      ScanRun layout ram linked m peers [.move src dst n] out
  | append {m a first mid b last out} (l : ScanRun layout ram linked m a first mid)
      (r : ScanRun layout ram linked mid b last out) :
      ScanRun layout ram linked m (a ++ b) (first ++ last) out

variable {a b : List Segment}

theorem ScanRun.time (run : ScanRun layout ram linked m peers a out) :
    peers.length = ticks a := by
  induction run with
  | idle => rfl
  | parent h _ | load h _ _ | move h _ => simpa [ticks, Segment.steps] using h
  | append _ _ ih jh => rw [List.length_append, ticks_append, ih, jh]

structure ScanPath (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (start : RegisterMachine) (s : CPU) (m : RegisterMachine)
    (peers : List (Option (PeerWrite layout ram))) (script : List Segment)
    (out : RegisterMachine) (v : CPU) : Prop where
  run : ScanRun layout ram linked m peers script out
  live : Live layout ram start s out v

theorem ScanPath.append (x : ScanPath layout ram linked start s m left a mid u)
    (y : ScanPath layout ram linked start s mid right b out v) :
    ScanPath layout ram linked start s m (left ++ right) (a ++ b) out v :=
  ⟨.append x.run y.run, y.live⟩

theorem Follows.scan (path : Follows linked u p v) (platform : DecoderPlatform layout ram start s)
    (here : Live layout ram start s m u) (time : peers.length = p.steps) :
    ∃ out, ScanPath layout ram linked start s m peers [.parent p] out v := by
  obtain ⟨out, run, live⟩ := LocalRun.scheduled path platform here time
  exact ⟨_, .parent time run, live⟩

end Discv5.ENRDecode.RISCV64
