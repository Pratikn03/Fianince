import json,sys
for l in open(sys.argv[1]):
    j=json.loads(l); m=j.get("message",{})
    if isinstance(m.get("content"),list):
        for c in m["content"]:
            if c.get("type")=="tool_use":
                print("#####",j.get("timestamp"),c["name"]); print(json.dumps(c["input"])[:int(sys.argv[2])])
            elif c.get("type")=="text": print("----",j.get("timestamp"),m["role"],c["text"][:600])
