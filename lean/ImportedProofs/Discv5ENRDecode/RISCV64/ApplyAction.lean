import ImportedProofs.Discv5ENRDecode.RISCV64.CopyAction
import ImportedProofs.Discv5ENRDecode.RISCV64.PortAction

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

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

theorem ScanHost.apply_action (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (atField : value.kind = .bytes → FieldAt linked s u input key value)
    (valid : Action.valid input value a) (pc : u.pc = Action.pc linked a)
    (time : peers.length = ticks (actionScript linked s input value a)) :
    ∃ final t, ScanPath layout ram linked start s m peers
        (actionScript linked s input value a) final t ∧ Applied linked s input rows u t value a := by
  cases a with
  | ignore | reject =>
    have nil : peers = [] := List.length_eq_zero_iff.mp time
    subst peers
    exact ⟨_, _, ⟨.idle, here⟩, r, reads, fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, pc, rfl, rfl⟩
  | identity =>
    obtain ⟨run, reading, indices, mem, flags, done⟩ := r.mark492 pc
    rw [actionScript, single_parent] at time
    obtain ⟨final, path⟩ := run.scan env.platform here time
    exact ⟨_, _, path, reading, by rw [mem]; exact reads, fun _ _ => by rw [mem],
      indices, done, flags, mem⟩
  | ipv4 => exact env.ipv4 here f reads r (atField valid.1) valid.2 pc time
  | ipv6 => exact env.ipv6 here f reads r (atField valid.1) valid.2 pc time
  | secp => exact env.secp here f reads r (atField valid.1) valid.2 pc time
  | port slot mask =>
    obtain ⟨bytes, port, slots⟩ := valid
    rcases slots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact env.port88 here f reads r (atField bytes) port pc time
    · exact env.port112 here f reads r (atField bytes) port pc time

def fieldScript (linked : LinkedImage) (s : CPU) (input : ByteList) (key value : Record) :=
  [.parent (dispatchPlan linked s input key value)] ++ actionScript linked s input value (action input key value)

theorem field_bound (linked : LinkedImage) (s : CPU) (input : ByteList) (key value : Record) :
    ticks (fieldScript linked s input key value) ≤ 325 := by
  rw [fieldScript, ticks_append, single_parent]
  exact Nat.add_le_add (dispatch_bound linked s input key value)
    (action_bound s linked input value (action_valid input key value))

theorem ScanHost.apply_field (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (exit : valueExit linked s u input key value)
    (wire : Wire s u input) (k : key.offset + key.length ≤ input.bytes.size)
    (val : value.kind = .bytes → value.offset + value.length ≤ input.bytes.size) (small : input.bytes.size ≤ 300)
    (time : peers.length = ticks (fieldScript linked s input key value)) :
    ∃ final t, ScanPath layout ram linked start s m peers (fieldScript linked s input key value) final t ∧
      Applied linked s input rows u t value (action input key value) := by
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers [.parent (dispatchPlan linked s input key value)]
    (actionScript linked s input value (action input key value)) time
  rw [single_parent] at hl
  obtain ⟨v, sel, pc, reading, data⟩ := r.dispatch exit (f.keys env.names) wire k val small
  obtain ⟨mid, path⟩ := sel.path.scan env.platform here hl
  obtain ⟨final, t, last, result⟩ := env.apply_action path.live (f.same sel.mem) (by rw [sel.mem]; exact reads)
    reading data (action_valid input key value) pc hr
  have mask := result.fields
  have mem := result.mem
  rw [sel.pair 26#5 (by decide)] at mask
  rw [sel.mem] at mem
  exact ⟨_, _, path.append last, result.reading, result.reads,
    fun a h => (result.outside a h).trans (by rw [sel.mem]), sel.pair.indices.trans result.indices,
    result.pc, mask, mem⟩

end Discv5.ENRDecode.RISCV64
