import ImportedProofs.Secp256k1Sign.RecordChangeSchedule
import Reference.Discv5StepCommit
import ImportedProofs.Secp256k1Sign.InitState
import ImportedProofs.Secp256k1Sign.RecordChangeAction

open Discv5
open RecordBuild.Change (prepared actionByte)

namespace RecordChangeFixture

open Discv5.RecordBuild Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 2600000
set_option maxRecDepth 48000

/-- A full table rejects a valid seventeenth key before signing. The
    reference must retain the entire original input for every action cursor. -/
def data : Input := ⟨37,(List.range 16).map fun j => ⟨[UInt8.ofNat (j+65)],[]⟩⟩
def request : Request := .entry ⟨[81],[]⟩
def word (q : BitVec 64) : BitVec 64 :=
  if q = 0 then 48 else if q = 8 then 5 else if q = 16 then 1 else if q = 24 then 81 else 0
def read (q : BitVec 64) : BitVec 8 := (word q).truncate 8

def secret (k : UInt8) : Vector UInt8 32 := Vector.ofFn fun j => if j.val == 31 then k else 0

theorem valid : Ordered data := by
  unfold Ordered Input.Valid
  simp only [data, List.length_map, List.length_range, List.mem_map, List.mem_range,
    EntrySet.capacity]
  constructor
  · refine ⟨le_rfl,?_⟩
    rintro _ ⟨j,_,rfl⟩
    simp [EntrySet.Entry.Valid,EntrySet.keyCapacity,EntrySet.valueCapacity]
  · rw [List.pairwise_map]
    simp only [SetEndpoint.key_before]
    decide +kernel

theorem event : EventData read word 0 request := by
  refine .entry rfl ?_ ⟨rfl,rfl,rfl,rfl⟩
  unfold Request.Valid
  exact ⟨⟨by decide,by decide,by decide⟩,by decide +kernel⟩

theorem full_table : full data request.writes = true := by decide +kernel

theorem witness :
    Ordered data ∧ EventData read word 0 request ∧
    (∀ j : Fin 6, ∀ i : Fin 8, read (BitVec.ofNat 64 (j.val*8 + i.val)) =
      Action.littleByte (word (BitVec.ofNat 64 (j.val*8))) i.val) ∧
    secret 1 ≠ secret 2 ∧
    ofBytesBE (secret 1).toList = 1 ∧ ofBytesBE (secret 2).toList = 2 ∧
    Release data request (secret 1) (secret 2) ∧
    (∀ sk, route data request sk = .full ∧
      (RecordChange.path request.endpoint (route data request sk)).filterMap RecordChange.Block.edge =
        [.save,.entry,.restore]) ∧
    (∀ (d : Fn) used, RecordChange.reference data d request.writes used = (data,none)) := by
  refine ⟨valid,event,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · intro h
    rw [full_table] at h
    contradiction
  · intro sk
    rw [route, full_table, if_pos rfl]
    exact ⟨rfl,rfl⟩
  · intro d used
    unfold RecordChange.reference change
    generalize h : SetEndpoint.update data.entries request.writes = out
    have eq := full_table
    unfold full at eq
    rw [h] at eq
    rcases out with ⟨b,es⟩
    change b = true at eq
    subst b
    rfl

end RecordChangeFixture

private def le (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun k : Fin 8 => UInt8.ofNat (n >>> (8*k.val))⟩

private def pack (n : Nat) (f : Nat → BitVec 8) : ByteArray :=
  ⟨Array.ofFn fun j : Fin n => UInt8.ofBitVec (f j.val)⟩

private def pad (n : Nat) (b : UInt8 := 0) : ByteArray := ⟨Array.replicate n b⟩

private def config : Init.Config :=
  ⟨Vector.ofFn fun j => if j.val == 31 then 1 else 0,1,
   Vector.ofFn fun j => UInt8.ofNat (7*j.val+1),1000,0,0,Vector.replicate 16 0,0,0,0,0,0⟩

private def event (tag : Nat) (body : ByteArray) :=
  le (16+body.size) ++ le tag ++ body

private def endpoint (family port : Nat) :=
  event 4 (le port ++ le family ++ pack 16 (fun j => BitVec.ofNat 8 (j+1)))

private def entry (key : String) :=
  event 5 (le key.toUTF8.size ++ key.toUTF8 ++ pad (16-key.toUTF8.size) ++ le 3 ++
    "abc".toUTF8 ++ pad 5 0xa9)

private structure Trial where
  events : ByteArray
  status : Nat
  capacity : Nat
  now : Nat := 1200
  scratch : Nat := 65536

private def trials : List Trial :=
  let shell := event 6 (pad 40 0x17) ++ event 7 (le 9) ++ event 8 (le 0)
  let invalid := event 9 (le 0)
  let malformed := le 17 ++ le 3 ++ le 0
  let dg := event 1 (le (2^64-1) ++ le 4 ++ pad 16 0x86 ++ le 3 ++ pad 8 0x12)
  let empty := ByteArray.empty
  let short := Step.room 0 - 1
  let one := Step.room 1
  let three := Step.room 3
  [⟨empty,0,Step.room 0,999,65536⟩,⟨empty,0,Step.room 0,2000,65536⟩,
   ⟨empty,0,Step.room 0,2^64-1,65536⟩,⟨empty,1,short,0,65536⟩,⟨empty,1,23,0,65536⟩,
   ⟨invalid,1,24,0,65535⟩,⟨invalid,3,24,0,65536⟩,⟨shell,0,three,1000,65536⟩,
   ⟨shell,1,three-1,999,65536⟩,⟨endpoint 6 9 ++ malformed,3,three,2000,65536⟩,
   ⟨entry "id",3,one,1200,65536⟩,⟨endpoint 4 65536,3,one,1200,65536⟩,
   ⟨endpoint 5 0,3,one,1200,65536⟩,⟨dg,0,one,1200,65536⟩,
   ⟨event 2 (le 301 ++ pad 304),0,one,1200,65536⟩,⟨pad 15,3,one,1200,65536⟩,
   ⟨endpoint 4 65535,0,one,1100,65536⟩,⟨entry "foo",0,one,1000,65536⟩,
   ⟨endpoint 6 90 ++ entry "k" ++ dg,0,three,2300,65536⟩,
   ⟨event 3 (pad 32),1,one-1,1100,65536⟩,⟨entry "foo" ++ invalid,3,one,3000,65536⟩]

/-- These fixtures start with no peers, requests or lookups. Every timer
    action and event outside that case is rejected by the generator. -/
private def expected (n : Init.Node) (i : Step.Input) : Except String (ByteArray × ByteArray) := do
  let some s := Step.prepare i | return (pack 2096 (n.byte config),pad 16 0xa5)
  let some key := config.scalar | throw "invalid key"
  let mut state := ({ n with drbgKey := s.key, now := UInt64.ofNat s.now.toNat }).byte config
  let mut record := n.record
  let mut actions := ByteArray.empty
  for command in s.work do
    match command with
    | .addNode wire => unless wire.size > 300 do throw "expected oversized record"
    | .datagram d => unless (OnDatagram.reference d).isNone do throw "expected packet rejection"
    | _ =>
      let some writes := command.writes | throw "unexpected handler"
      let (next,output) := RecordChange.reference record key writes actions.size
      let some out := output | throw "expected RECORD"
      state := RecordBuild.stateByte (prepared state record writes) (some out.encoding)
      record := next
      actions := actions ++ pack out.reservation.length (actionByte actions.size out.encoding)
  let view : Timers.Input :=
    ⟨0,fun _ => ⟨0,0,0⟩,n.nextPing.toBitVec,fun _ => ⟨0,0,0⟩,0⟩
  let mut ping := view.nextPing
  for act in s.timers view false do
    match act with
    | .nextPing t => ping := t
    | .advance _ => pure ()
    | _ => throw "unexpected timer action"
  let some w := i.wakeup actions.size ping 0 (List.replicate 32 ⟨0,0⟩) | throw "missing WAKEUP"
  let data := actions ++ pack w.reservation.length w.byte
  let final := pack 2096 fun j =>
    if 160 ≤ j ∧ j < 168 then Action.littleByte ping (j-160) else state j
  return (final,le s.offset ++ le (s.used+data.size) ++ data)

private def vectors : Except String ByteArray := do
  let (0,some n) := Init.reference config | throw "init failed"
  let mut out := pack 152 config.byte
  for t in trials, k in [:trials.length] do
    let entropy := Vector.ofFn fun j : Fin 32 => UInt8.ofNat (j.val*13 + k + 1)
    let i : Step.Input := ⟨n.nodeId,n.now.toBitVec,n.drbgKey,⟨BitVec.ofNat 64 t.now,entropy⟩,
      t.scratch,fun j => (t.events.data[j]?.getD 0).toBitVec,t.events.size,t.capacity⟩
    unless i.check.status.toNat == t.status do throw s!"case {k} status"
    let (state,actions) ← expected n i
    unless t.events.size ≤ 512 && actions.size ≤ 768 && t.capacity ≤ 81944 do throw "extent"
    out := out ++ le t.status ++ le t.scratch ++ le t.capacity ++ le t.now ++
      (⟨entropy.toArray⟩ : ByteArray) ++ le 552 ++ le 40 ++ le t.events.size ++ pad 16 0xc7 ++
      t.events ++ pad (512-t.events.size) 0xcd ++ state ++ actions ++ pad (768-actions.size) 0xa5
  return out

def main (args : List String) : IO Unit := do
  match vectors with
  | .error message => throw (IO.userError message)
  | .ok out =>
    unless out.size == 152 + 3480 * trials.length do throw (IO.userError "wrong vector extent")
    if let [path] := args then IO.FS.writeBinFile path out
    IO.println s!"{trials.length} Step cases passed"
