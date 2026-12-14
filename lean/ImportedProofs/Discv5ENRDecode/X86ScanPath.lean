import ImportedProofs.Discv5ENRDecode.X86Publish

import ImportedProofs.Discv5ENRDecode.X86PortBranch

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

inductive ScanPath (base : Val) (layout : LinkLayout) (a : Authority) : Cpu → Cpu → Nat → List ScanEvent → Prop
  | idle {t limit} : ScanPath base layout a t t limit []
  | parent {t u trace limit} (run : Limited limit (family base layout) a t trace u) :
      ScanPath base layout a t u limit (trace.map ScanEvent.scalar)
  | load {t u e n events} (site : IsLoad e) (run : Loaded base layout a e t u n events) :
      ScanPath base layout a t u 70 (seenLoad base layout e t events)
  | copy {t u src dst events} (run : Copied base layout a .key t u src dst 33 events) :
      ScanPath base layout a t u 38 (seenCopy layout .key t events)
  | trans {t u v l r p q} (first : ScanPath base layout a t u l p) (last : ScanPath base layout a u v r q) :
      ScanPath base layout a t v (l + r) (p ++ q)
  | relax {t u l r p} (path : ScanPath base layout a t u l p) (bound : l ≤ r) :
      ScanPath base layout a t u r p

variable {fuel : Nat} {script : List ScanEvent}

theorem ScanPath.keeps_code (p : ScanPath base layout a t u fuel script)
    {parts : List (Array UInt8)} {addr : Val} (code : Crypto.X86_64.Linked.CodeAuthority parts addr a)
    (image : loaded parts addr t) : loaded parts addr u := by
  induction p with
  | idle => exact image
  | relax _ _ ih => exact ih image
  | parent run => exact run.1.keeps_code code image
  | load _ run => exact run.keeps_code code image
  | copy run => exact run.keeps_code code image
  | trans _ _ ih ih' => exact ih' (ih image)

structure ScanContext (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu)
    (extent off : Nat) (wire : ByteArray) : Prop where
  mapping : ParseMapping base layout a s extent off wire
  table : TableRights s a
  output : OutputRights s a off wire
  input : WireRights s a base layout off wire
  names : NameMapping base layout a s
  load : LoadMapping base layout a s
  copy : CopyMapping base layout a s
  valid : (dataBase s off).toNat + wire.size ≤ 2^64
  small : wire.size ≤ 300

structure ScanImages (base : Val) (layout : LinkLayout) (t : Cpu) : Prop where
  parent : loaded (chunks layout) base t
  table : loaded nameImage (namePtr base) t
  load : loaded loadImage (loadBase base) t
  copy : loaded copyImage (copyBase base) t

theorem ScanImages.after (img : ScanImages base layout t)
    (ctx : ScanContext base layout a s extent off wire) (run : ScanPath base layout a t u fuel script) :
    ScanImages base layout u :=
  ⟨run.keeps_code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ img.parent,
    run.keeps_code ctx.names.code img.table,
    run.keeps_code (ctx.load.authority ctx.mapping.toClearRights) img.load,
    run.keeps_code (ctx.copy.authority ctx.mapping.toClearRights) img.copy⟩

inductive Action
  | ignore | reject | identity | ipv4 | ipv6 | port (slot : Nat) (mask : Val) | secp
  deriving DecidableEq

instance (wire : ByteArray) (value : Record) : Decidable (validIdentity wire value) := by
  unfold validIdentity
  infer_instance

instance (wire : ByteArray) (value : Record) : Decidable (canonicalPort wire value) := by
  unfold canonicalPort leadingValid
  infer_instance

def action (wire : ByteArray) (key value : Record) : Action :=
  if value.kind = .bytes then
    let k := wireRowBytes wire key
    if k = KEY_ID then if validIdentity wire value then .identity else .reject
    else if k = KEY_IP then if value.length = 4 then .ipv4 else .ignore
    else if k = KEY_UDP then if canonicalPort wire value then .port 88 2 else .ignore
    else if k = KEY_IP6 then if value.length = 16 then .ipv6 else .ignore
    else if k = KEY_UDP6 then if canonicalPort wire value then .port 112 8 else .ignore
    else if k = keySecp256k1 then if value.length = 33 then .secp else .reject
    else .ignore
  else .ignore

def fieldEffect (s : Cpu) (off : Nat) (wire : ByteArray) (value : Record)
    (m m' : Mem) : Action → Prop
  | .ignore | .reject => m' = m
  | .identity => m' = localWrite s m 24 (localRead s m 24 ||| 1)
  | .ipv4 => m' = flagWrite s (ipWrite s m off value) 1
  | .ipv6 => m' = flagWrite s (ip6Write s m off value) 4
  | .port slot mask => ∃ (mem : Mem) (v : Val), KeepsFrame s m mem ∧ Unchanged m mem (outputBase s) 3208 ∧
      v.toNat = Discv5.LoadBE.reference (rowBytes wire value) ∧
      m' = flagWrite s (outputWrite s mem slot v) mask
  | .secp => ∃ mem before, FieldFrame s off wire m mem ∧ Unchanged m before (outputBase s) 3208 ∧
      ChangesOnly before mem (compressedPtr s) 33 ∧
      Discv5.Copy.X86_64.readBytes mem (compressedPtr s) 33 = (rowBytes wire value).map UInt8.toBitVec ∧
      m' = localWrite s mem 24 (localRead s mem 24 ||| 2)

end Discv5.ENRDecode.X86_64
