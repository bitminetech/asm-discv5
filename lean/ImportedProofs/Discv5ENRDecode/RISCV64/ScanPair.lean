import ImportedProofs.Discv5ENRDecode.RISCV64.PointPair
import ImportedProofs.Discv5ENRDecode.RISCV64.ScriptPublic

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

theorem Both.weaken (cost : k ≤ b) (h : Both x y i j m l k) : Both x y i j m l b := by
  obtain ⟨tr, steps, done⟩ := h
  exact ⟨tr, steps.trans cost, done⟩

theorem Both.scan (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (call : AtZero linked x.s (zeroStart linked x.s))
    (call' : AtZero linked y.s (zeroStart linked y.s))
    (p : Parsed linked x.s input size u) (q : Parsed linked y.s input size u')
    (here : x.Here m u) (here' : y.Here l u') :
    Both x y i j m l (1112803 + pointBudget linked) := by
  obtain ⟨_, _, path, cost, im, frame, fr, outcome⟩ :=
    p.scan left.scan here call parsed (peerWindow_length x.env i _)
  obtain ⟨_, _, path', _, im', frame', fr', outcome'⟩ :=
    q.scan right.scan here' call' parsed (peerWindow_length y.env j _)
  rw [peerWindow_length] at cost
  refine Both.prepend (.scan path.run) (.scan path'.run)
    (congrArg Trace.scan (parsed_same regs linked input rows))
    (Nat.add_le_add_right cost (pointBudget linked)) ?_
  rcases outcome with ⟨bad, pc, no⟩ | yes <;> rcases outcome' with ⟨bad', pc', no'⟩ | yes'
  · have bound : 16 ≤ pointBudget linked := by
      unfold pointBudget identityBudget signatureBudget
      omega
    exact Both.weaken bound (Both.invalid regs path.live path'.live im im' pc pc'
      frame frame' fr fr' bad)
  · exact False.elim (no ⟨yes'.shape, yes'.required⟩)
  · exact False.elim (no' ⟨yes.shape, yes.required⟩)
  · exact Both.point left right regs parsed p.admitted.2 (p.blank call).1 (q.blank call').1
      yes yes' path.live path'.live

end Discv5.ENRDecode.RISCV64
