import ImportedProofs.Discv5ENRDecode.RISCV64.ScanMove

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

theorem ScanHost.port88 (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (atField : FieldAt linked s u input key value)
    (valid : canonicalPort input.bytes value) (pc : u.pc = linkedAddress linked + 594#64)
    (time : peers.length = ticks (actionScript linked s input value (.port 88 2))) :
    ∃ final t, ScanPath layout ram linked start s m peers
        (actionScript linked s input value (.port 88 2)) final t ∧
      Applied linked s input rows u t value (.port 88 2) := by
  obtain ⟨first, child, kept, ptr, args⟩ := r.enter594 atField env.buffers valid pc
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers
    [.parent (plan594 linked +++ jalPlan linked 598), .load (payloadStart s input value) value.length]
    [.parent (plan602 linked s)] time
  obtain ⟨mid, path, saved, resume, result⟩ := env.read_value here f atField.wire
    atField.valFit first kept ptr args hl
  have next := child.loaded args
  obtain ⟨finished, write⟩ := next.set602 env.buffers env.enough path.live.perms
    (by rw [saved.mem]; exact reads) (by rw [resume]; cases linked <;> rfl)
  rw [single_parent] at hr
  obtain ⟨final, last⟩ := finished.path.scan env.platform path.live hr
  rw [saved.mem, show 10#5 = (10 : Reg) from rfl, result] at write
  exact ⟨_, _, path.append last, finished.image, finished.read,
    fun a h => (finished.outside a h).trans (by rw [saved.mem]), saved.indices.trans finished.indices,
    finished.next, finished.mask.trans saved.fields, write⟩

theorem ScanHost.port112 (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (r : Reading linked s input rows u) (atField : FieldAt linked s u input key value)
    (valid : canonicalPort input.bytes value) (pc : u.pc = linkedAddress linked + 726#64)
    (time : peers.length = ticks (actionScript linked s input value (.port 112 8))) :
    ∃ final t, ScanPath layout ram linked start s m peers
        (actionScript linked s input value (.port 112 8)) final t ∧
      Applied linked s input rows u t value (.port 112 8) := by
  obtain ⟨first, child, kept, ptr, args⟩ := r.enter726 atField env.buffers valid pc
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_script peers
    [.parent (plan726 linked +++ jalPlan linked 730), .load (payloadStart s input value) value.length]
    [.parent (plan734 linked s)] time
  obtain ⟨mid, path, saved, resume, result⟩ := env.read_value here f atField.wire
    atField.valFit first kept ptr args hl
  have next := child.loaded args
  obtain ⟨finished, write⟩ := next.set734 env.buffers env.enough path.live.perms
    (by rw [saved.mem]; exact reads) (by rw [resume]; cases linked <;> rfl)
  rw [single_parent] at hr
  obtain ⟨final, last⟩ := finished.path.scan env.platform path.live hr
  rw [saved.mem, show 10#5 = (10 : Reg) from rfl, result] at write
  exact ⟨_, _, path.append last, finished.image, finished.read,
    fun a h => (finished.outside a h).trans (by rw [saved.mem]), saved.indices.trans finished.indices,
    finished.next, finished.mask.trans saved.fields, write⟩

end Discv5.ENRDecode.RISCV64
