import ImportedProofs.Discv5ENRDecode.RISCV64.SignaturePair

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

def identityBudget (linked : LinkedImage) := 5 + (HashCall.limit linked + signatureBudget linked)

theorem Both.identity (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (data : DataReady x rows record key a) (data' : DataReady y rows record key a')
    (h : PointOutcome linked x.s a u input size rows record key)
    (h' : PointOutcome linked y.s a' u' input size rows record key)
    (here : x.Here m u) (here' : y.Here l u') :
    Both x y i j m l (identityBudget linked) := by
  rcases h.branch with ⟨no, bad, pc⟩ | ⟨pc, bytes, ok, plain⟩ <;>
    rcases h'.branch with ⟨no', bad', pc'⟩ | ⟨pc', bytes', ok', plain'⟩
  · have p := h.state
    have q := h'.state
    obtain ⟨tr, cost, a, b⟩ := Both.invalid (i := i) (j := j) regs here here'
      p.reading.image q.reading.image pc pc' p.frame q.frame p.frozen q.frozen bad
    refine ⟨tr, ?_, a, b⟩
    unfold identityBudget signatureBudget
    omega
  · cases no.symm.trans ok'
  · cases no'.symm.trans ok
  · obtain ⟨_, _, _, _, pre, site, call, live, id⟩ :=
      left.node.node left.scan left.image h here pc bytes ok plain _ (peerWindow_length x.env i 5)
        x.env (i + 5)
    obtain ⟨_, _, _, _, pre', site', call', live', id'⟩ :=
      right.node.node right.scan right.image h' here' pc' bytes' ok' plain' _ (peerWindow_length y.env j 5)
        y.env (j + 5)
    have tail := Both.hash regs site site' call call'
      (left.node.cover left.hashText site call.path) (right.node.cover right.hashText site' call'.path)
      (Both.signature left right regs data data' id id' live live')
    exact Both.prepend (.single pre) (.single pre') rfl (Nat.le_refl _) tail

end Discv5.ENRDecode.RISCV64
