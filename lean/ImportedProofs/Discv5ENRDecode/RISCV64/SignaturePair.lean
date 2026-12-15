import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderPair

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

open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (stepBound)
open Discv5.Imported.Secp256k1Verify.RISCV64 (acceptedBound)

variable {x y : Lane linked input size} {i j k b : Nat} {l r : RegisterMachine} {tr tr' : Trace}
  {a' u' t' v' : CPU} {initial initial' : Memory}

def signatureTrace (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record) : Trace :=
  .join (localTrace 6 (signPlan linked s).obs)
    (.join (.scan [.move (wireAddr s input (sigOffset rows)) (scratchPtr s 8) 64])
      (localTrace 11 (headerPlan linked s).obs))

theorem signature_same (regs : s.regs = t.regs) (linked : LinkedImage)
    (input : ByteList) (rows : Array Record) :
    signatureTrace linked s input rows = signatureTrace linked t input rows := by
  simp only [signatureTrace, signPlan, headerPlan, plan876, plan898, wireAddr,
    scratchPtr, frameBase, rowBase, tableRegion, CPU.reg, regs]

theorem Lane.signature (host : AuthHost x) (data : DataReady x rows record key a)
    (id : HashCall.Identified linked x.s a t input rows record key) (here : x.Here m t) (i : Nat) :
    ∃ out v, x.Path i m (signatureTrace linked x.s input rows) out ∧ x.Here out v ∧
      BeforeHeader linked x.s t v input rows record := by
  obtain ⟨_, res, _⟩ := data.result
  obtain ⟨_, _, o, v, h1, h2, h3, live, stage⟩ :=
    host.moves.signature host.scan here id.state id.pc (id.row res x.buffers host.scan.enough)
      data.parsed data.shape res.required _ _ _ (peerWindow_length x.env i 6)
      (peerWindow_length x.env (i + 6) 450) (peerWindow_length x.env (i + 6 + 450) 11)
  exact ⟨o, v, .join (.single h1) (.join (.move h2) (.single h3)), live, stage⟩

def signatureBudget (linked : LinkedImage) := 467 + (1731 + digestBudget linked)

theorem Both.signature (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (data : DataReady x rows record key a) (data' : DataReady y rows record key a')
    (id : HashCall.Identified linked x.s a t input rows record key)
    (id' : HashCall.Identified linked y.s a' t' input rows record key)
    (here : x.Here m t) (here' : y.Here l t') :
    Both x y i j m l (signatureBudget linked) := by
  obtain ⟨_, _, path, live, done⟩ := Lane.signature left data id here i
  obtain ⟨_, _, path', live', done'⟩ := Lane.signature right data' id' here' j
  exact Both.prepend path path' (signature_same regs linked input rows)
    (Nat.le_refl (signatureBudget linked))
    (Both.suffix left right regs data data' id id' done done' live live')

end Discv5.ENRDecode.RISCV64
