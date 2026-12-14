import ImportedProofs.Discv5ENRDecode.X86Action

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

variable {m m' m'' : Mem} {j : Nat}

def Action.mask : Action → Val
  | .identity => 1
  | .secp => 2
  | _ => 0

structure LocalEffect (s : Cpu) (m m' : Mem) (mask : Val) : Prop where
  ptr : localRead s m' 8 = localRead s m 8
  count : localRead s m' 16 = localRead s m 16
  width : localRead s m' 32 = localRead s m 32
  flags : localRead s m' 24 = localRead s m 24 ||| mask

theorem LocalEffect.pass (same : Unchanged m m' (localBase s) 56) : LocalEffect s m m' 0 := by
  refine ⟨same.word (j := 8) (by decide), same.word (j := 16) (by decide), same.word (j := 32) (by decide), ?_⟩
  have flags : localRead s m' 24 = localRead s m 24 := same.word (j := 24) (by decide)
  simp [flags]

theorem LocalEffect.set (s : Cpu) (m : Mem) (mask : Val) :
    LocalEffect s m (localWrite s m 24 (localRead s m 24 ||| mask)) mask :=
  ⟨local_same (by decide) (by decide) (by decide), local_same (by decide) (by decide) (by decide),
    local_same (by decide) (by decide) (by decide), local_self⟩

theorem LocalEffect.before {mask : Val} (last : LocalEffect s m' m'' mask)
    (same : Unchanged m m' (localBase s) 56) : LocalEffect s m m'' mask := by
  have first := LocalEffect.pass same
  refine ⟨last.ptr.trans first.ptr, last.count.trans first.count, last.width.trans first.width, ?_⟩
  rw [last.flags, first.flags]
  simp

theorem output_locals (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (m : Mem) (j : Nat) (bound : j + 8 ≤ 3208) (val : Val) :
    Unchanged m (outputWrite s m j val) (localBase s) 56 :=
  ((changes_word m (outputBase s + BitVec.ofNat 64 j) val).output h o bound).1.locals

theorem flag_locals (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (m : Mem) (val : Val) : Unchanged m (flagWrite s m val) (localBase s) 56 :=
  output_locals h o m 120 (by decide) _

theorem field_locals {act : Action} (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (eff : fieldEffect s off wire value m m' act)
    (bound : ∀ j mask, act = .port j mask → j + 8 ≤ 3208) :
    LocalEffect s m m' act.mask := by
  cases act with
  | ignore | reject =>
    change m' = m at eff
    subst m'
    exact LocalEffect.pass (fun _ _ => rfl)
  | identity =>
    rw [show m' = _ from eff]
    exact LocalEffect.set s m 1
  | secp =>
    obtain ⟨z, _, f, _, _, _, rfl⟩ := eff
    exact (LocalEffect.set s z 2).before f.frame.locals
  | port slot mask =>
    obtain ⟨z, v, f, _, _, rfl⟩ := eff
    exact LocalEffect.pass ((f.locals.trans (output_locals h o z slot (bound _ _ rfl) v)).trans
      (flag_locals h o _ mask))
  | ipv4 =>
    have change : ChangesOnly m (ipWrite s m off value) (outputBase s + BitVec.ofNat 64 80) 4 :=
      putField_only m (outputBase s) 80 (m.readSize .d (keyAddress s off value))
    change m' = flagWrite s (ipWrite s m off value) 1 at eff
    subst m'
    exact LocalEffect.pass ((change.output h o (by decide)).1.locals.trans (flag_locals h o _ 1))
  | ipv6 =>
    change m' = flagWrite s (ip6Write s m off value) 4 at eff
    subst m'
    unfold ip6Write
    exact LocalEffect.pass (((output_locals h o m 96 (by decide) _).trans
      (output_locals h o _ 104 (by decide) _)).trans (flag_locals h o _ 4))

theorem action_bounds (wire : ByteArray) (key value : Record) (j : Nat) (mask : Val)
    (isPort : action wire key value = .port j mask) : j + 8 ≤ 3208 := by
  unfold action at isPort
  dsimp only at isPort
  split_ifs at isPort <;> cases isPort <;> decide

end Discv5.ENRDecode.X86_64
