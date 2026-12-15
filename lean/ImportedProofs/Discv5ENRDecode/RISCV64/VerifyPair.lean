import ImportedProofs.Discv5ENRDecode.RISCV64.FinalPair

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

theorem peerWindow_three {α : Type} (env : Nat → α) (tick first second last : Nat) :
    peerWindow env tick first ++ peerWindow env (tick + first) second ++
      peerWindow env (tick + first + second) last = peerWindow env tick (first + second + last) := by
  rw [peerWindow_append, Nat.add_assoc tick first second, peerWindow_append]

def verificationTrace (linked : LinkedImage) (s : CPU) (gs : List (List Access)) (d : Decision) :=
  Trace.verify (verifyPlan linked) gs (d.plan linked s)

theorem verification_same (regs : s.regs = t.regs) (linked : LinkedImage)
    (gs : List (List Access)) (d : Decision) :
    verificationTrace linked s gs d = verificationTrace linked t gs d := by
  cases d <;> simp only [verificationTrace, Decision.plan, plan992, scratchPtr, CPU.reg, regs]

theorem verification_limit (bound : groups.length ≤ acceptedBound) (linked : LinkedImage)
    (s : CPU) (d : Decision) :
    (verificationTrace linked s groups d).steps + 16 ≤ acceptedBound + 26 := by
  have b : (d.plan linked s).steps ≤ 5 := by
    cases d <;> simp [Decision.plan, Plan.join, plan990, plan992, plan1000]
  change 5 + groups.length + (d.plan linked s).steps + 16 ≤ _
  omega

theorem Lane.verify (host : AuthHost x) (data : DataReady x rows record key a)
    (id : HashCall.Identified linked x.s a t input rows record key)
    (h : Digested linked x.s t u input rows record) (here : x.Here m u) (i : Nat) :
    ∃ gs d out v, Verification linked x.s u record key gs d ∧
      x.Here out v ∧ AuthOutcome linked x.s a v input size rows record key ∧
      ∀ alt w, Verifier.Path (verifyEntry linked u) alt w →
        alt.length = gs.length ∧ x.Path i m (verificationTrace linked x.s alt d) out := by
  obtain ⟨_, res, _⟩ := data.result
  obtain ⟨gs, d, proof, run⟩ := h.verify id res host.scan host.verifier here
  obtain ⟨out, v, _, live, final, again⟩ := run _ _ _ (peerWindow_length x.env i 5)
    (peerWindow_length x.env (i + 5) gs.length)
    (peerWindow_length x.env (i + 5 + gs.length) (d.plan linked x.s).steps)
  refine ⟨gs, d, out, v, proof, live, final, ?_⟩
  intro alt w path
  obtain ⟨len, pass⟩ := again alt w path
  rw [peerWindow_three, ← len] at pass
  exact ⟨len, .verify pass⟩

theorem Both.verify (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (data : DataReady x rows record key a) (data' : DataReady y rows record key a')
    (id : HashCall.Identified linked x.s a t input rows record key)
    (id' : HashCall.Identified linked y.s a' t' input rows record key)
    (h : Digested linked x.s t u input rows record) (h' : Digested linked y.s t' u' input rows record)
    (here : x.Here m u) (here' : y.Here l u') : Both x y i j m l (acceptedBound + 26) := by
  obtain ⟨gs, d, mid, v, proof, live, final, again⟩ := Lane.verify left data id h here i
  obtain ⟨hs, e, r, v', proof', live', final', again'⟩ := Lane.verify right data' id' h' here' j
  obtain ⟨rfl, common, w, w', p, q⟩ := proof.common proof' regs
  obtain ⟨len, path⟩ := again common w p
  obtain ⟨_, path'⟩ := again' common w' q
  have cost : common.length ≤ acceptedBound := len ▸ proof.bound
  exact Both.prepend path path' (verification_same regs linked common d)
    (verification_limit cost linked x.s d) (Both.result regs data data' live live' final final')

end Discv5.ENRDecode.RISCV64
