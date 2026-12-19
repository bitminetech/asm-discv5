import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyPair
import ImportedProofs.Discv5ENRDecode.RISCV64.HashScope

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

variable {which : HashCall.Purpose} {es es' : List Access}

theorem Both.hash (regs : x.s.regs = y.s.regs)
    (h : HashCall.At linked x.s which n u) (h' : HashCall.At linked y.s which n v)
    (left : HashCall.Checked (HashCall.binding linked) u x.env i m es mid)
    (right : HashCall.Checked (HashCall.binding linked) v y.env j l es' r)
    (cover : ∀ a ∈ es, a.Within x.layout.observed)
    (cover' : ∀ a ∈ es', a.Within y.layout.observed)
    (tail : Both x y (i + HashCall.time linked n) (j + HashCall.time linked n) mid r k) :
    Both x y i j m l (HashCall.limit linked + k) := by
  have sel : u.reg 13 ≠ 0 := by rw [h.mode]; decide
  have eq := (left.path.same right.path (h.public h' regs) sel).1
  subst es'
  exact Both.attach (.digest h left cover) (.digest h' right cover') rfl
    (Nat.add_le_add_right (HashCall.time_bound linked (HashCall.Purpose.bound h.valid)) k) tail

theorem Both.digest (left : AuthHost x) (right : AuthHost y) (regs : x.s.regs = y.s.regs)
    (data : DataReady x rows record key a) (data' : DataReady y rows record key a')
    (id : HashCall.Identified linked x.s a t input rows record key)
    (id' : HashCall.Identified linked y.s a' t' input rows record key)
    (h : Signed linked x.s t u input rows record) (h' : Signed linked y.s t' u' input rows record)
    (here : x.Here m u) (here' : y.Here l u') :
    Both x y i j m l (6 + (HashCall.limit linked + (acceptedBound + 26))) := by
  obtain ⟨_, _, _, _, pre, site, call, live, dig⟩ :=
    h.digest data.small (left.digest _ (signed_bound data.small)) left.scan left.image here
      (peerWindow_length x.env i 6) x.env (i + 6)
  obtain ⟨_, _, _, _, pre', site', call', live', dig'⟩ :=
    h'.digest data'.small (right.digest _ (signed_bound data'.small)) right.scan right.image here'
      (peerWindow_length y.env j 6) y.env (j + 6)
  have tail := Both.hash regs site site' call call'
    ((left.digest _ (signed_bound data.small)).cover left.hashText site call.path)
    ((right.digest _ (signed_bound data'.small)).cover right.hashText site' call'.path)
    (Both.verify left right regs data data' id id' dig dig' live live')
  exact Both.prepend (.single pre) (.single pre') rfl (Nat.le_refl _) tail

end Discv5.ENRDecode.RISCV64
