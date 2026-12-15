import ImportedProofs.Discv5ENRDecode.RISCV64.CryptoPublic
import ImportedProofs.Discv5ENRDecode.RISCV64.Publication
import ImportedProofs.Discv5ENRDecode.RISCV64.EarlyExit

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
open Rlp.Reference (Record)
open EthLib.Networking.Enr (Enr)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

/-- Lossless stage boundaries. Copy and load segments specify the addresses and
widths from which their exact linked traces are computed. -/
inductive Trace
  | scan (script : List Segment)
  | zero (events : List Discv5.Zero.RISCV64.Access)
  | parse (events : List Rlp.Baseline.Event)
  | point (setup : Plan) (body : List (List Access)) (resume : Plan)
  | hash (count : Nat) (events : List Access)
  | header (events : List Discv5.RLPHeader.RISCV64.Access)
  | verify (setup : Plan) (body : List (List Access)) (resume : Plan)
  | join (first rest : Trace)

def Trace.steps : Trace → Nat
  | .scan script => ticks script
  | .zero _ => 16042
  | .parse es => es.length
  | .point a gs b | .verify a gs b => a.steps + gs.length + b.steps
  | .hash count _ => count
  | .header es => es.length
  | .join x y => x.steps + y.steps

/-- The same environment supplies every instruction slot, including all callees. -/
inductive Chain (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (env : Nat → Option (PeerWrite layout ram)) :
    Nat → RegisterMachine → Trace → RegisterMachine → Prop where
  | scan {i m script out}
      (run : ScanRun layout ram linked m (peerWindow env i (ticks script)) script out) :
      Chain layout ram linked env i m (.scan script) out
  | zero {i m u out}
      (run : ZeroRun layout ram linked u m (peerWindow env i 16042) out)
      (mapped : ∃ p, ZeroMap layout p (zeroAddress linked) u) :
      Chain layout ram linked env i m (.zero (zeroTrace linked u)) out
  | parse {i s input ok m u out v}
      (run : ParseRun layout ram linked s input ok m u
        (peerWindow env i (parseTrace linked s input).length) out v)
      (mapped : ∀ a, (parsePlace linked s).footprint (parseRequest s input ok).call a → layout.observed a) :
      Chain layout ram linked env i m (.parse (parseTrace linked s input)) out
  | point {i s m gs out}
      (run : PointStage layout ram linked s m (peerWindow env i (4 + gs.length + 1)) gs out) :
      Chain layout ram linked env i m (.point (pointPlan linked s) gs (plan858 linked)) out
  | hash {i u m events out}
      (run : HashCall.Run (HashCall.binding linked) u env i m events out)
      (safe : ∀ a ∈ events, a.Within layout.observed) :
      Chain layout ram linked env i m (.hash (HashCall.cost (HashCall.binding linked) u) events) out
  | header {i p m out}
      (run : HeaderCall.Receipt layout ram p linked m
        (peerWindow env i (Discv5.RLPHeader.RISCV64.callTrace m (headerAddress linked)).length) out)
      (code : ∀ a, (Discv5.RLPHeader.RISCV64.textRegion (headerAddress linked)).Contains a → layout.observed a)
      (data : ∀ a, (Discv5.RLPHeader.RISCV64.output m).Contains a → layout.observed a) :
      Chain layout ram linked env i m
        (.header (Discv5.RLPHeader.RISCV64.callTrace m (headerAddress linked))) out
  | verify {i s m gs d out}
      (run : VerifyStage layout ram linked s m
        (peerWindow env i (5 + gs.length + (d.plan linked s).steps)) gs d out) :
      Chain layout ram linked env i m (.verify (verifyPlan linked) gs (d.plan linked s)) out
  | join {i m x mid y out}
      (first : Chain layout ram linked env i m x mid)
      (rest : Chain layout ram linked env (i + x.steps) mid y out) :
      Chain layout ram linked env i m (.join x y) out

def localTrace (n : Nat) (es : List Access) := Trace.scan [.parent ⟨n, es⟩]

theorem Chain.single {es : List Access}
    (h : NativeLocal layout ram linked m (peerWindow env tick n) es out) :
    Chain layout ram linked env tick m (localTrace n es) out := by
  apply Chain.scan
  exact ScanRun.parent (peerWindow_length ..) h

theorem Chain.move {src dst : Addr}
    (h : MoveRun layout ram linked src dst n m (peerWindow env tick (7 * n + 2)) out) :
    Chain layout ram linked env tick m (.scan [.move src dst n]) out := by
  apply Chain.scan
  exact ScanRun.move (peerWindow_length ..) h

theorem Chain.digest {which : HashCall.Purpose} {es : List Access}
    (site : HashCall.At linked s which n u)
    (run : HashCall.Run (HashCall.binding linked) u env tick m es out)
    (safe : ∀ a ∈ es, a.Within layout.observed) :
    Chain layout ram linked env tick m (.hash (HashCall.time linked n) es) out := by
  rw [← site.duration]
  exact .hash run safe

end Discv5.ENRDecode.RISCV64
